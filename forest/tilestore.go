package forest

import (
	"container/list"
	"encoding/binary"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
	"slices"
	"sync"

	"github.com/utreexo/utreexo"
)

const (
	// tileDir 64-bit layout:
	//   [63]    inline (1 = full 1-leaf tile stored inline; localIdx in bits 0..7)
	//   [62]    isCold (0 = hot_seg, 1 = cold_seg)
	//   [53..61] liveCount (9 bits: 2..256)
	//   [30..52] segOffset >> 6 (23 bits: 64-byte aligned offsets up to 512 MiB)
	//   [0..29]  segID (30 bits: up to 1B segments)
	tileDirInlineBit  uint64 = 1 << 63
	tileDirColdBit    uint64 = 1 << 62
	tileDirCountShift        = 53
	tileDirCountMask  uint64 = (1 << 9) - 1
	tileDirOffShift          = 30
	tileDirOffMask    uint64 = (1 << 23) - 1
	tileDirSegIDMask  uint64 = (1 << 30) - 1

	tileRecHeaderSize = 64

	// Default segment roll threshold: 256 MiB (strictly below the 512 MiB max offset).
	defaultSegRollSize uint64 = 256 << 20

	// Maximum gap and window size for coalesced elevator-sorted batch reads.
	prefetchMaxGap    uint64 = 64 << 10 // 64 KiB
	prefetchMaxWindow uint64 = 1 << 20  // 1 MiB

	// Tiles within hotWindowTiles of the rightmost tip go to the hot stream; older
	// tiles go directly to the cold stream.
	hotWindowTiles uint64 = 65536 // ~16.7M leaves (~5,000 modern blocks)
)

func makeInlineDirEntry(localIdx uint8) uint64 {
	return tileDirInlineBit | uint64(localIdx)
}

func isInlineDirEntry(e uint64) bool {
	return e&tileDirInlineBit != 0
}

func inlineDirLocalIdx(e uint64) uint8 {
	return uint8(e & 0xFF)
}

func makeDiskDirEntry(isCold bool, liveCount uint16, segOffset uint64, segID uint32) uint64 {
	var e uint64
	if isCold {
		e |= tileDirColdBit
	}
	e |= (uint64(liveCount) & tileDirCountMask) << tileDirCountShift
	e |= ((segOffset >> 6) & tileDirOffMask) << tileDirOffShift
	e |= uint64(segID) & tileDirSegIDMask
	return e
}

func unpackDiskDirEntry(e uint64) (isCold bool, liveCount uint16, segOffset uint64, segID uint32) {
	isCold = e&tileDirColdBit != 0
	liveCount = uint16((e >> tileDirCountShift) & tileDirCountMask)
	segOffset = ((e >> tileDirOffShift) & tileDirOffMask) << 6
	segID = uint32(e & tileDirSegIDMask)
	return
}

func tileRecordAlignedSize(liveCount uint16) uint64 {
	// Header 64B + liveCount*32B rounded up to 64B boundary.
	return tileRecHeaderSize + uint64((liveCount+1)&^1)*32
}

func tileRecordRawSize(liveCount uint16) uint64 {
	return tileRecHeaderSize + uint64(liveCount)*32
}

func tileMemCost(liveCount int) int64 {
	return int64(96 + liveCount*32)
}

// segKey uniquely identifies a hot or cold tile segment file.
type segKey struct {
	isCold bool
	segID  uint32
}

type segStat struct {
	liveBytes  uint64
	totalBytes uint64
}

func tileSegPath(dbpath string, k segKey) string {
	if k.isCold {
		return filepath.Join(dbpath, fmt.Sprintf("cold_seg_%06d.dat", k.segID))
	}
	return filepath.Join(dbpath, fmt.Sprintf("hot_seg_%06d.dat", k.segID))
}

// encodeTileRecord encodes a multi-leaf tile (liveCount >= 2) into a 64-byte-aligned
// buffer: [tileID:8B | mask:32B | liveCount:4B | crc32c:4B | pad:16B | hashes:N*32B | alignPad].
func encodeTileRecord(dst []byte, tileID uint64, mask mask256, hashes []utreexo.Hash) []byte {
	n := uint16(len(hashes))
	aligned := int(tileRecordAlignedSize(n))
	if cap(dst) < aligned {
		dst = make([]byte, aligned)
	} else {
		dst = dst[:aligned]
	}

	binary.LittleEndian.PutUint64(dst[0:8], tileID)
	binary.LittleEndian.PutUint64(dst[8:16], mask[0])
	binary.LittleEndian.PutUint64(dst[16:24], mask[1])
	binary.LittleEndian.PutUint64(dst[24:32], mask[2])
	binary.LittleEndian.PutUint64(dst[32:40], mask[3])
	binary.LittleEndian.PutUint32(dst[40:44], uint32(n))
	// Clear CRC slot and 16-byte pad before computing CRC.
	clear(dst[44:64])

	off := tileRecHeaderSize
	for i := range hashes {
		copy(dst[off:off+32], hashes[i][:])
		off += 32
	}
	if off < aligned {
		clear(dst[off:aligned])
	}

	// CRC32C covers tileID(8) + mask(32) + liveCount(4) + liveHashes(n*32).
	crc := crc32.Update(0, crc32cTable, dst[0:44])
	crc = crc32.Update(crc, crc32cTable, dst[tileRecHeaderSize:tileRecHeaderSize+int(n)*32])
	binary.LittleEndian.PutUint32(dst[44:48], crc)
	return dst
}

// decodeTileRecord parses and CRC32C-verifies a tile record from buf.
func decodeTileRecord(buf []byte, expectedTileID uint64, checkTileID bool) (uint64, compactTile, error) {
	if len(buf) < tileRecHeaderSize {
		return 0, compactTile{}, fmt.Errorf("tile record too short: %d", len(buf))
	}
	tid := binary.LittleEndian.Uint64(buf[0:8])
	if checkTileID && tid != expectedTileID {
		return 0, compactTile{}, fmt.Errorf("tile record ID mismatch: got %d, want %d", tid, expectedTileID)
	}
	var mask mask256
	mask[0] = binary.LittleEndian.Uint64(buf[8:16])
	mask[1] = binary.LittleEndian.Uint64(buf[16:24])
	mask[2] = binary.LittleEndian.Uint64(buf[24:32])
	mask[3] = binary.LittleEndian.Uint64(buf[32:40])
	liveCount := binary.LittleEndian.Uint32(buf[40:44])
	wantCRC := binary.LittleEndian.Uint32(buf[44:48])

	if liveCount < 2 || liveCount > tileLeaves {
		return 0, compactTile{}, fmt.Errorf("tile %d invalid liveCount %d", tid, liveCount)
	}
	rawLen := tileRecHeaderSize + int(liveCount)*32
	if len(buf) < rawLen {
		return 0, compactTile{}, fmt.Errorf("tile %d truncated record: %d < %d", tid, len(buf), rawLen)
	}
	gotCRC := crc32.Update(0, crc32cTable, buf[0:44])
	gotCRC = crc32.Update(gotCRC, crc32cTable, buf[tileRecHeaderSize:rawLen])
	if gotCRC != wantCRC {
		return 0, compactTile{}, fmt.Errorf("tile %d CRC32C mismatch: got %08x, want %08x", tid, gotCRC, wantCRC)
	}
	if mask.count() != int(liveCount) {
		return 0, compactTile{}, fmt.Errorf("tile %d mask popcount %d != liveCount %d", tid, mask.count(), liveCount)
	}

	hashes := make([]utreexo.Hash, liveCount)
	off := tileRecHeaderSize
	for i := uint32(0); i < liveCount; i++ {
		copy(hashes[i][:], buf[off:off+32])
		off += 32
	}
	return tid, compactTile{mask: mask, hashes: hashes}, nil
}

type cachedTileItem struct {
	tileID uint64
	ct     compactTile
	cost   int64
}

// tileStore manages Tier-0 full tiles (tileID < numLeaves >> 8) across:
//   - dirty: uncommitted modifications since last Flush (or entire store when dbpath == "").
//   - tileDir: committed 8-byte descriptors for all full tiles on disk.
//   - tailNursery (50% budget) + coldLRU (50% budget): scan-resistant compact RAM cache.
//   - hot_seg_XXXXXX.dat & cold_seg_XXXXXX.dat: generational append-only segment files.
type tileStore struct {
	dbpath      string // empty in NewMemory mode
	segRollSize uint64

	// Uncommitted dirty full tiles (modified since last Flush).
	// A dirty entry with mask.isEmpty() indicates the tile was emptied.
	dirty      map[uint64]compactTile
	dirtyBytes int64

	// Dirty row-8 roots tracked since last Flush (so WAL logs only changed 32B roots).
	dirtyRow8 map[uint64]utreexo.Hash

	// Committed directory of full tiles on disk (len == committedTileCount).
	tileDir []uint64

	// Active hot/cold segment state (committed offsets updated on Flush).
	hotSegID   uint32
	hotSegEnd  uint64
	coldSegID  uint32
	coldSegEnd uint64

	// Per-segment live/total byte accounting (for O(1) compaction selection).
	segStats map[segKey]*segStat

	// cacheMu protects tailNursery, coldLRU, and segFiles so concurrent RLock
	// readers (GetHash, GetLeafPosition, Prove) and parallel posIdx readbacks are race-free.
	cacheMu sync.Mutex

	nurseryBudget int64
	nurseryBytes  int64
	nurseryMap    map[uint64]*list.Element
	nurseryList   *list.List // front = newest, back = oldest to evict

	coldBudget int64
	coldBytes  int64
	coldMap    map[uint64]*list.Element
	coldList   *list.List // front = MRU, back = LRU to evict

	segFiles map[segKey]*os.File
}

func newTileStore(dbpath string, maxCacheMemory int64) *tileStore {
	half := maxCacheMemory / 2
	if half < 0 {
		half = 0
	}
	return &tileStore{
		dbpath:        dbpath,
		segRollSize:   defaultSegRollSize,
		dirty:         make(map[uint64]compactTile),
		dirtyRow8:     make(map[uint64]utreexo.Hash),
		segStats:      make(map[segKey]*segStat),
		nurseryBudget: half,
		nurseryMap:    make(map[uint64]*list.Element),
		nurseryList:   list.New(),
		coldBudget:    half,
		coldMap:       make(map[uint64]*list.Element),
		coldList:      list.New(),
		segFiles:      make(map[segKey]*os.File),
	}
}

func (s *tileStore) isMemoryOnly() bool {
	return s.dbpath == ""
}

func (s *tileStore) getSegFileLocked(k segKey, create bool) (*os.File, bool, error) {
	if f, ok := s.segFiles[k]; ok {
		return f, false, nil
	}
	p := tileSegPath(s.dbpath, k)
	flags := os.O_RDWR
	var created bool
	if create {
		if _, err := os.Stat(p); os.IsNotExist(err) {
			created = true
		}
		flags |= os.O_CREATE
	}
	f, err := os.OpenFile(p, flags, 0o600)
	if err != nil {
		return nil, false, err
	}
	s.segFiles[k] = f
	return f, created, nil
}

func (s *tileStore) closeSegFile(k segKey) error {
	s.cacheMu.Lock()
	defer s.cacheMu.Unlock()
	if f, ok := s.segFiles[k]; ok {
		delete(s.segFiles, k)
		return f.Close()
	}
	return nil
}

func (s *tileStore) closeAllFiles() error {
	s.cacheMu.Lock()
	defer s.cacheMu.Unlock()
	var firstErr error
	for k, f := range s.segFiles {
		if err := f.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
		delete(s.segFiles, k)
	}
	return firstErr
}

// isInlineOneLeaf reports whether tileID is currently a committed full 1-leaf
// inline tile (not overridden by a dirty entry). Allows GetHash/GetLeafPosition
// to serve inline 1-leaf tiles with 0 disk I/O and 0 cache lookups.
func (s *tileStore) isInlineOneLeaf(tileID uint64) (localIdx uint8, ok bool) {
	if s.isMemoryOnly() {
		return 0, false
	}
	if _, isDirty := s.dirty[tileID]; isDirty {
		return 0, false
	}
	if tileID >= uint64(len(s.tileDir)) {
		return 0, false
	}
	e := s.tileDir[tileID]
	if isInlineDirEntry(e) {
		return inlineDirLocalIdx(e), true
	}
	return 0, false
}

// put stores a copy of the updated compact live state of full tile tileID into
// the dirty map.
func (s *tileStore) put(tileID uint64, mask mask256, hashes []utreexo.Hash, tileRoot utreexo.Hash) {
	var cp []utreexo.Hash
	if len(hashes) > 0 {
		cp = make([]utreexo.Hash, len(hashes))
		copy(cp, hashes)
	}
	s.putOwned(tileID, mask, cp, tileRoot)
}

// putOwned stores the updated compact live state of full tile tileID into the
// dirty map, taking ownership of hashes without copying. Caller must not retain
// or mutate hashes afterward.
func (s *tileStore) putOwned(tileID uint64, mask mask256, hashes []utreexo.Hash, tileRoot utreexo.Hash) {
	if s.isMemoryOnly() {
		if mask.isEmpty() {
			delete(s.dirty, tileID)
			return
		}
		s.dirty[tileID] = compactTile{mask: mask, hashes: hashes}
		return
	}

	s.cacheMu.Lock()
	s.putOwnedCacheLocked(tileID, mask, hashes, tileRoot)
	s.cacheMu.Unlock()
}

// putOwnedCacheLocked is like putOwned when the caller already holds s.cacheMu.
func (s *tileStore) putOwnedCacheLocked(tileID uint64, mask mask256, hashes []utreexo.Hash, tileRoot utreexo.Hash) {
	if s.isMemoryOnly() {
		if mask.isEmpty() {
			delete(s.dirty, tileID)
			return
		}
		s.dirty[tileID] = compactTile{mask: mask, hashes: hashes}
		return
	}

	// Remove any stale clean cached copy so readers always see the dirty version.
	s.evictCleanKeyLocked(tileID)

	if prev, existed := s.dirty[tileID]; existed {
		s.dirtyBytes -= tileMemCost(len(prev.hashes))
	}

	if len(hashes) == 0 {
		hashes = nil
	}
	s.dirty[tileID] = compactTile{mask: mask, hashes: hashes}
	s.dirtyBytes += tileMemCost(len(hashes))
	s.dirtyRow8[tileID] = tileRoot
}

// deleteTile removes a tile past numFullTiles when Undo shrinks numLeaves backward.
func (s *tileStore) deleteTile(tileID uint64) {
	if prev, existed := s.dirty[tileID]; existed {
		s.dirtyBytes -= tileMemCost(len(prev.hashes))
		delete(s.dirty, tileID)
	}
	if !s.isMemoryOnly() {
		delete(s.dirtyRow8, tileID)
		s.cacheMu.Lock()
		s.evictCleanKeyLocked(tileID)
		s.cacheMu.Unlock()
	}
}

func (s *tileStore) evictCleanKeyLocked(tileID uint64) {
	if el, ok := s.nurseryMap[tileID]; ok {
		item := el.Value.(*cachedTileItem)
		s.nurseryBytes -= item.cost
		s.nurseryList.Remove(el)
		delete(s.nurseryMap, tileID)
	}
	if el, ok := s.coldMap[tileID]; ok {
		item := el.Value.(*cachedTileItem)
		s.coldBytes -= item.cost
		s.coldList.Remove(el)
		delete(s.coldMap, tileID)
	}
}

func (s *tileStore) insertNurseryLocked(tileID uint64, ct compactTile) {
	cost := tileMemCost(len(ct.hashes))
	if el, ok := s.nurseryMap[tileID]; ok {
		item := el.Value.(*cachedTileItem)
		s.nurseryBytes -= item.cost
		item.ct = ct
		item.cost = cost
		s.nurseryBytes += cost
		s.nurseryList.MoveToFront(el)
	} else {
		// Remove from coldLRU if present so a tile lives in at most one zone.
		if cel, ok := s.coldMap[tileID]; ok {
			citem := cel.Value.(*cachedTileItem)
			s.coldBytes -= citem.cost
			s.coldList.Remove(cel)
			delete(s.coldMap, tileID)
		}
		item := &cachedTileItem{tileID: tileID, ct: ct, cost: cost}
		el := s.nurseryList.PushFront(item)
		s.nurseryMap[tileID] = el
		s.nurseryBytes += cost
	}
	for s.nurseryBytes > s.nurseryBudget && s.nurseryList.Len() > 0 {
		back := s.nurseryList.Back()
		item := back.Value.(*cachedTileItem)
		s.nurseryBytes -= item.cost
		s.nurseryList.Remove(back)
		delete(s.nurseryMap, item.tileID)
	}
}

func (s *tileStore) insertColdLocked(tileID uint64, ct compactTile) {
	// Never evict or duplicate a tile already pinned in Tail Nursery.
	if _, inNursery := s.nurseryMap[tileID]; inNursery {
		return
	}
	cost := tileMemCost(len(ct.hashes))
	if el, ok := s.coldMap[tileID]; ok {
		item := el.Value.(*cachedTileItem)
		s.coldBytes -= item.cost
		item.ct = ct
		item.cost = cost
		s.coldBytes += cost
		s.coldList.MoveToFront(el)
	} else {
		item := &cachedTileItem{tileID: tileID, ct: ct, cost: cost}
		el := s.coldList.PushFront(item)
		s.coldMap[tileID] = el
		s.coldBytes += cost
	}
	for s.coldBytes > s.coldBudget && s.coldList.Len() > 0 {
		back := s.coldList.Back()
		item := back.Value.(*cachedTileItem)
		s.coldBytes -= item.cost
		s.coldList.Remove(back)
		delete(s.coldMap, item.tileID)
	}
}

// get retrieves a full tile's compact representation.
// Safe for concurrent callers holding f.mu.RLock() (and parallel posIdx readbacks).
func (s *tileStore) get(tileID uint64, mid *midTree) (compactTile, bool, error) {
	if ct, ok := s.dirty[tileID]; ok {
		if ct.mask.isEmpty() {
			return compactTile{}, false, nil
		}
		return ct, true, nil
	}
	if s.isMemoryOnly() {
		return compactTile{}, false, nil
	}

	if tileID >= uint64(len(s.tileDir)) {
		return compactTile{}, false, nil
	}
	entry := s.tileDir[tileID]
	if entry == 0 {
		return compactTile{}, false, nil
	}
	if isInlineDirEntry(entry) {
		// Full 1-leaf inline tile: hash lives directly in Tier-1 midTree (0 disk I/O if warm/inline!).
		localIdx := inlineDirLocalIdx(entry)
		h, err := mid.tileRoot(tileID)
		if err != nil {
			return compactTile{}, false, err
		}
		if h == emptyHash {
			return compactTile{}, false, nil
		}
		var mask mask256
		mask.set(localIdx)
		return compactTile{mask: mask, hashes: []utreexo.Hash{h}}, true, nil
	}

	// Check Tail Nursery and Cold LRU caches.
	s.cacheMu.Lock()
	if el, ok := s.nurseryMap[tileID]; ok {
		ct := el.Value.(*cachedTileItem).ct
		s.cacheMu.Unlock()
		return ct, true, nil
	}
	if el, ok := s.coldMap[tileID]; ok {
		ct := el.Value.(*cachedTileItem).ct
		s.coldList.MoveToFront(el)
		s.cacheMu.Unlock()
		return ct, true, nil
	}

	isCold, liveCount, segOff, segID := unpackDiskDirEntry(entry)
	k := segKey{isCold: isCold, segID: segID}
	f, _, err := s.getSegFileLocked(k, false)
	s.cacheMu.Unlock()
	if err != nil {
		return compactTile{}, false, fmt.Errorf("open segment %+v for tile %d: %w", k, tileID, err)
	}

	rawSize := tileRecordRawSize(liveCount)
	var stackBuf [tileRecHeaderSize + tileLeaves*32]byte
	buf := stackBuf[:rawSize]
	if _, err := f.ReadAt(buf, int64(segOff)); err != nil {
		return compactTile{}, false, fmt.Errorf("read tile %d from %+v@%d: %w", tileID, k, segOff, err)
	}
	_, ct, err := decodeTileRecord(buf, tileID, true)
	if err != nil {
		return compactTile{}, false, err
	}

	s.cacheMu.Lock()
	s.insertColdLocked(tileID, ct)
	s.cacheMu.Unlock()
	return ct, true, nil
}

// readLeafHash reads a single leaf hash at (tileID, localIdx) for a full tile,
// avoiding full-tile cache churn on rare collision readbacks and using the inline
// fast path when available.
func (s *tileStore) readLeafHash(tileID uint64, localIdx uint8, mid *midTree) (utreexo.Hash, error) {
	if local, ok := s.isInlineOneLeaf(tileID); ok {
		if local != localIdx {
			return emptyHash, nil
		}
		return mid.tileRoot(tileID)
	}
	ct, ok, err := s.get(tileID, mid)
	if err != nil || !ok {
		return emptyHash, err
	}
	return ct.leafHash(localIdx), nil
}

// prefetchBatch loads compact tiles for every full tileID (< limitFullTile) in
// tileIDs into out (same length as tileIDs). Disk misses are sorted by
// (isCold, segID, segOffset) and coalesced into 256 KB..1 MB sequential ReadAt
// windows so spinning HDDs avoid random seeks. Cold prefetches never evict Tail Nursery.
func (s *tileStore) prefetchBatch(tileIDs []uint64, limitFullTile uint64, mid *midTree, out []compactTile) error {
	type diskMiss struct {
		outIdx  int
		tileID  uint64
		isCold  bool
		segID   uint32
		segOff  uint64
		rawSize uint64
	}

	type inlineLookup struct {
		outIdx   int
		tileID   uint64
		localIdx uint8
	}

	var misses []diskMiss
	var inlineLookups []inlineLookup

	s.cacheMu.Lock()
	for i, tid := range tileIDs {
		if tid >= limitFullTile {
			continue
		}
		if ct, ok := s.dirty[tid]; ok {
			if !ct.mask.isEmpty() {
				out[i] = ct
			}
			continue
		}
		if s.isMemoryOnly() || tid >= uint64(len(s.tileDir)) {
			continue
		}
		entry := s.tileDir[tid]
		if entry == 0 {
			continue
		}
		if isInlineDirEntry(entry) {
			inlineLookups = append(inlineLookups, inlineLookup{
				outIdx:   i,
				tileID:   tid,
				localIdx: inlineDirLocalIdx(entry),
			})
			continue
		}
		if el, ok := s.nurseryMap[tid]; ok {
			out[i] = el.Value.(*cachedTileItem).ct
			continue
		}
		if el, ok := s.coldMap[tid]; ok {
			out[i] = el.Value.(*cachedTileItem).ct
			s.coldList.MoveToFront(el)
			continue
		}

		isCold, liveCount, segOff, segID := unpackDiskDirEntry(entry)
		misses = append(misses, diskMiss{
			outIdx:  i,
			tileID:  tid,
			isCold:  isCold,
			segID:   segID,
			segOff:  segOff,
			rawSize: tileRecordRawSize(liveCount),
		})
	}
	s.cacheMu.Unlock()

	// Resolve 1-leaf inline tiles outside s.cacheMu so tiles.cacheMu and
	// mid.cacheMu are never nested.
	for _, il := range inlineLookups {
		h, err := mid.tileRoot(il.tileID)
		if err != nil {
			return err
		}
		if h != emptyHash {
			var mask mask256
			mask.set(il.localIdx)
			out[il.outIdx] = compactTile{mask: mask, hashes: []utreexo.Hash{h}}
		}
	}

	if len(misses) == 0 {
		return nil
	}

	// Elevator-sort misses by (isCold, segID, segOff) for sequential I/O.
	slices.SortFunc(misses, func(a, b diskMiss) int {
		if a.isCold != b.isCold {
			if !a.isCold {
				return -1
			}
			return 1
		}
		if a.segID != b.segID {
			if a.segID < b.segID {
				return -1
			}
			return 1
		}
		if a.segOff < b.segOff {
			return -1
		}
		if a.segOff > b.segOff {
			return 1
		}
		return 0
	})

	// Coalesce nearby misses in the same segment into <= 1 MiB sequential ReadAt windows.
	var readBuf []byte
	for i := 0; i < len(misses); {
		m0 := misses[i]
		winStart := m0.segOff
		winEnd := m0.segOff + m0.rawSize
		j := i + 1
		for j < len(misses) {
			mj := misses[j]
			if mj.isCold != m0.isCold || mj.segID != m0.segID {
				break
			}
			nextEnd := mj.segOff + mj.rawSize
			if mj.segOff > winEnd && (mj.segOff-winEnd) > prefetchMaxGap {
				break
			}
			if nextEnd-winStart > prefetchMaxWindow {
				break
			}
			if nextEnd > winEnd {
				winEnd = nextEnd
			}
			j++
		}

		k := segKey{isCold: m0.isCold, segID: m0.segID}
		s.cacheMu.Lock()
		f, _, err := s.getSegFileLocked(k, false)
		s.cacheMu.Unlock()
		if err != nil {
			return fmt.Errorf("prefetch open segment %+v: %w", k, err)
		}

		winLen := int(winEnd - winStart)
		if cap(readBuf) < winLen {
			readBuf = make([]byte, winLen)
		} else {
			readBuf = readBuf[:winLen]
		}
		if _, err := f.ReadAt(readBuf, int64(winStart)); err != nil && err != io.EOF {
			return fmt.Errorf("prefetch read %+v@%d len=%d: %w", k, winStart, winLen, err)
		}

		s.cacheMu.Lock()
		for p := i; p < j; p++ {
			mp := misses[p]
			rel := int(mp.segOff - winStart)
			_, ct, err := decodeTileRecord(readBuf[rel:rel+int(mp.rawSize)], mp.tileID, true)
			if err != nil {
				s.cacheMu.Unlock()
				return fmt.Errorf("prefetch decode tile %d in %+v@%d: %w", mp.tileID, k, mp.segOff, err)
			}
			out[mp.outIdx] = ct
			// Insert into Cold LRU only; Tail Nursery is untouched.
			s.insertColdLocked(mp.tileID, ct)
		}
		s.cacheMu.Unlock()

		i = j
	}

	return nil
}

// rebuildSegStats reconstructs segStats from tileDir and actual on-disk segment file sizes.
func (s *tileStore) rebuildSegStats() error {
	s.segStats = make(map[segKey]*segStat)
	for _, e := range s.tileDir {
		if e == 0 || isInlineDirEntry(e) {
			continue
		}
		isCold, liveCount, segOff, segID := unpackDiskDirEntry(e)
		k := segKey{isCold: isCold, segID: segID}
		st := s.segStats[k]
		if st == nil {
			st = &segStat{}
			s.segStats[k] = st
		}
		sz := tileRecordAlignedSize(liveCount)
		st.liveBytes += sz
		if end := segOff + sz; end > st.totalBytes {
			st.totalBytes = end
		}
	}
	// Populate actual file sizes for all existing segment files on disk so closed
	// segments with 0 live bytes are also known and eligible for cleanup/compaction.
	entries, err := os.ReadDir(s.dbpath)
	if err != nil {
		return err
	}
	for _, de := range entries {
		if de.IsDir() {
			continue
		}
		k, ok := parseTileSegName(de.Name())
		if !ok {
			continue
		}
		info, err := de.Info()
		if err != nil {
			continue
		}
		st := s.segStats[k]
		if st == nil {
			st = &segStat{}
			s.segStats[k] = st
		}
		if uint64(info.Size()) > st.totalBytes {
			st.totalBytes = uint64(info.Size())
		}
	}
	return nil
}

func parseTileSegName(name string) (segKey, bool) {
	var id uint32
	if n, err := fmt.Sscanf(name, "hot_seg_%06d.dat", &id); err == nil && n == 1 &&
		name == fmt.Sprintf("hot_seg_%06d.dat", id) {
		return segKey{isCold: false, segID: id}, true
	}
	if n, err := fmt.Sscanf(name, "cold_seg_%06d.dat", &id); err == nil && n == 1 &&
		name == fmt.Sprintf("cold_seg_%06d.dat", id) {
		return segKey{isCold: true, segID: id}, true
	}
	return segKey{}, false
}

func parseUndoSegName(name string) (uint32, bool) {
	var id uint32
	if n, err := fmt.Sscanf(name, "undo_seg_%06d.dat", &id); err == nil && n == 1 &&
		name == fmt.Sprintf("undo_seg_%06d.dat", id) {
		return id, true
	}
	return 0, false
}
