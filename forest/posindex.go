package forest

import (
	"bufio"
	"encoding/binary"
	"fmt"
	"hash/crc32"
	"io"
	"math/bits"
	"os"
	"unsafe"

	"github.com/utreexo/utreexo"
)

const (
	posShardCount    = 256
	posMinShardSlots = 16 // 256 bytes/shard -> 64 KB total minimum across 256 shards

	// Max load factor 85% (17/20): ~3.4 GB at 180M live UTXOs.
	posLoadNum = 17
	posLoadDen = 20

	posSnapshotMagic   uint32 = 0x55585049 // "UXPI"
	posSnapshotVersion uint32 = 1
)

var crc32cTable = crc32.MakeTable(crc32.Castagnoli)

// posSlot is a 16-byte aligned, pointer-free Robin Hood hash table slot (4 per 64B cache line).
//
//   - tag == 0 marks an empty slot.
//   - tag != 0 holds LittleEndian.Uint64(hash[1:9]) with 0 remapped to 1.
//     Together with the 8-bit shard index (hash[0]), this gives 72 bits of in-place identity.
//   - val holds packed (addIndex: 19b | leafPos: 44b) when bit 63 (overflowFlagBit) is 0.
//   - When bit 63 (overflowFlagBit) is 1, a true 72-bit tag collision occurred; all live
//     keys sharing this (shard, tag) live in shard.overflow, and val &^ overflowFlagBit
//     stores the count of live overflow entries for this tag.
type posSlot struct {
	tag uint64
	val uint64
}

// hashTag extracts the 64-bit Robin Hood tag from bytes 1..8 of h, remapping 0 -> 1.
func hashTag(h utreexo.Hash) uint64 {
	t := binary.LittleEndian.Uint64(h[1:9])
	if t == 0 {
		return 1
	}
	return t
}

// leafReader resolves the full 32-byte leaf hash stored at leafPos for exact
// verification and 72-bit tag collision disambiguation.
type leafReader func(leafPos uint64) (utreexo.Hash, error)

type posShard struct {
	slots       []posSlot // length is always a power of 2 >= posMinShardSlots
	count       uint64    // number of occupied slots in slots (tag != 0)
	liveEntries uint64    // exact number of live keys in this shard (incl. overflow)
	overflow    map[utreexo.Hash]uint64
}

func (s *posShard) init(initialSlots uint64) {
	n := nextPow2(initialSlots)
	if n < posMinShardSlots {
		n = posMinShardSlots
	}
	s.slots = make([]posSlot, n)
	s.count = 0
	s.liveEntries = 0
	s.overflow = nil
}

func (s *posShard) clear() {
	clear(s.slots)
	s.count = 0
	s.liveEntries = 0
	s.overflow = nil
}

// maxSlotsBeforeGrow returns the maximum occupied slots allowed before doubling.
func maxSlotsBeforeGrow(capSlots uint64) uint64 {
	return (capSlots * posLoadNum) / posLoadDen
}

// grow doubles the shard capacity purely in RAM without touching disk or leaf hashes.
func (s *posShard) grow() {
	oldSlots := s.slots
	newLen := uint64(len(oldSlots)) * 2
	if newLen < posMinShardSlots {
		newLen = posMinShardSlots
	}
	newSlots := make([]posSlot, newLen)
	mask := newLen - 1

	for _, entry := range oldSlots {
		if entry.tag == 0 {
			continue
		}
		cur := entry
		idx := cur.tag & mask
		dist := uint64(0)
		for {
			existing := newSlots[idx]
			if existing.tag == 0 {
				newSlots[idx] = cur
				break
			}
			eDist := (idx - (existing.tag & mask)) & mask
			if eDist < dist {
				newSlots[idx] = cur
				cur = existing
				dist = eDist
			}
			idx = (idx + 1) & mask
			dist++
		}
	}

	s.slots = newSlots
}

// get looks up h in the shard.
// If needsVerify is true, the caller must confirm the full 32-byte hash at
// unpackLeafPos(packed) matches h (costs zero extra I/O when the tile is already read).
// If needsVerify is false and found is true, h matched via the exact 32-byte overflow map.
func (s *posShard) get(h utreexo.Hash) (packed uint64, needsVerify bool, found bool) {
	slots := s.slots
	mask := uint64(len(slots)) - 1
	tag := hashTag(h)
	idx := tag & mask
	dist := uint64(0)

	for {
		slot := slots[idx]
		if slot.tag == 0 {
			return 0, false, false
		}
		if slot.tag == tag {
			if slot.val&overflowFlagBit != 0 {
				v, ok := s.overflow[h]
				return v, false, ok
			}
			return slot.val, true, true
		}
		sDist := (idx - (slot.tag & mask)) & mask
		if sDist < dist {
			return 0, false, false
		}
		idx = (idx + 1) & mask
		dist++
	}
}

// insert inserts (h, packed) into the shard.
// If an existing non-overflow slot has the same 72-bit tag, readLeaf is called to
// distinguish an exact duplicate key (overwrite) from a true 72-bit collision
// (promote both entries into shard.overflow and set overflowFlagBit).
func (s *posShard) insert(h utreexo.Hash, packed uint64, readLeaf leafReader) error {
	if s.count+1 > maxSlotsBeforeGrow(uint64(len(s.slots))) {
		s.grow()
	}

	slots := s.slots
	mask := uint64(len(slots)) - 1
	tag := hashTag(h)

	cur := posSlot{tag: tag, val: packed}
	idx := tag & mask
	dist := uint64(0)
	swapped := false

	for {
		slot := slots[idx]
		if slot.tag == 0 {
			slots[idx] = cur
			s.count++
			s.liveEntries++
			return nil
		}

		if !swapped && slot.tag == tag {
			if slot.val&overflowFlagBit != 0 {
				if _, exists := s.overflow[h]; !exists {
					s.overflow[h] = packed
					slots[idx].val++
					s.liveEntries++
				} else {
					s.overflow[h] = packed
				}
				return nil
			}

			// Same 72-bit tag on a normal slot: verify full 32-byte key via readLeaf.
			existingHash, err := readLeaf(unpackLeafPos(slot.val))
			if err != nil {
				return fmt.Errorf("posindex collision readback at pos %d: %w", unpackLeafPos(slot.val), err)
			}
			if existingHash == h {
				// Exact duplicate key overwrite.
				slots[idx].val = packed
				return nil
			}

			// True 72-bit tag collision: promote both keys to overflow map.
			if s.overflow == nil {
				s.overflow = make(map[utreexo.Hash]uint64, 2)
			}
			s.overflow[existingHash] = slot.val
			s.overflow[h] = packed
			slots[idx].val = overflowFlagBit | 2
			s.liveEntries++
			return nil
		}

		sDist := (idx - (slot.tag & mask)) & mask
		if sDist < dist {
			slots[idx] = cur
			cur = slot
			dist = sDist
			swapped = true
		}
		idx = (idx + 1) & mask
		dist++
	}
}

// backwardShiftDelete removes slot idx and shifts subsequent displaced entries back,
// leaving zero tombstones.
func (s *posShard) backwardShiftDelete(idx uint64) {
	slots := s.slots
	mask := uint64(len(slots)) - 1
	s.count--
	for {
		next := (idx + 1) & mask
		ns := slots[next]
		if ns.tag == 0 || (ns.tag&mask) == next {
			slots[idx] = posSlot{}
			return
		}
		slots[idx] = ns
		idx = next
	}
}

// deleteKey removes h from the shard using backward-shift deletion.
// If expectedPos != noExpectedPos, a normal slot matches iff unpackLeafPos(slot.val) == expectedPos
// (avoiding a redundant tile read when the caller already verified the leaf).
// Otherwise readLeaf is used to confirm full 32-byte equality before deleting.
const noExpectedPos uint64 = ^uint64(0)

func (s *posShard) deleteKey(h utreexo.Hash, expectedPos uint64, readLeaf leafReader) (bool, error) {
	slots := s.slots
	mask := uint64(len(slots)) - 1
	tag := hashTag(h)
	idx := tag & mask
	dist := uint64(0)

	for {
		slot := slots[idx]
		if slot.tag == 0 {
			return false, nil
		}
		if slot.tag == tag {
			if slot.val&overflowFlagBit != 0 {
				if _, ok := s.overflow[h]; !ok {
					return false, nil
				}
				delete(s.overflow, h)
				s.liveEntries--
				rem := (slot.val &^ overflowFlagBit) - 1
				if rem > 0 {
					slots[idx].val = overflowFlagBit | rem
					return true, nil
				}
				if len(s.overflow) == 0 {
					s.overflow = nil
				}
				s.backwardShiftDelete(idx)
				return true, nil
			}

			// Normal slot: verify identity before removing.
			if expectedPos != noExpectedPos {
				if unpackLeafPos(slot.val) != expectedPos {
					return false, nil
				}
			} else if readLeaf != nil {
				existingHash, err := readLeaf(unpackLeafPos(slot.val))
				if err != nil {
					return false, fmt.Errorf("posindex delete verify at pos %d: %w", unpackLeafPos(slot.val), err)
				}
				if existingHash != h {
					return false, nil
				}
			}

			s.liveEntries--
			s.backwardShiftDelete(idx)
			return true, nil
		}
		sDist := (idx - (slot.tag & mask)) & mask
		if sDist < dist {
			return false, nil
		}
		idx = (idx + 1) & mask
		dist++
	}
}

// pop looks up h in the shard and removes it in a single probe pass, returning
// its packed (addIndex | leafPos) value. Used by BulkSession Pass 1 where full
// 256-bit delHash verification is deferred to Pass 2.
func (s *posShard) pop(h utreexo.Hash) (packed uint64, found bool) {
	slots := s.slots
	mask := uint64(len(slots)) - 1
	tag := hashTag(h)
	idx := tag & mask
	dist := uint64(0)

	for {
		slot := slots[idx]
		if slot.tag == 0 {
			return 0, false
		}
		if slot.tag == tag {
			if slot.val&overflowFlagBit != 0 {
				v, ok := s.overflow[h]
				if !ok {
					return 0, false
				}
				delete(s.overflow, h)
				s.liveEntries--
				rem := (slot.val &^ overflowFlagBit) - 1
				if rem > 0 {
					slots[idx].val = overflowFlagBit | rem
					return v, true
				}
				if len(s.overflow) == 0 {
					s.overflow = nil
				}
				s.backwardShiftDelete(idx)
				return v, true
			}

			v := slot.val
			s.liveEntries--
			s.backwardShiftDelete(idx)
			return v, true
		}
		sDist := (idx - (slot.tag & mask)) & mask
		if sDist < dist {
			return 0, false
		}
		idx = (idx + 1) & mask
		dist++
	}
}

// posIndex is a 256-sharded live-UTXO-only Robin Hood position index.
// Shards are partitioned by hash[0], allowing lock-free parallel sharded batch
// passes and L3-resident per-shard access (~13.2 MB/shard at 180M live UTXOs).
type posIndex struct {
	shards [posShardCount]posShard
}

func newPosIndex(expectedLiveLeaves uint64) *posIndex {
	p := &posIndex{}
	var perShardSlots uint64 = posMinShardSlots
	if expectedLiveLeaves > 0 {
		perShardEntries := (expectedLiveLeaves + posShardCount - 1) / posShardCount
		// Target <= 80% initial load so presized shards avoid immediate doubling.
		needSlots := (perShardEntries*5 + 3) / 4
		perShardSlots = nextPow2(needSlots)
		if perShardSlots < posMinShardSlots {
			perShardSlots = posMinShardSlots
		}
	}
	for i := range p.shards {
		p.shards[i].init(perShardSlots)
	}
	return p
}

func (p *posIndex) Clear() {
	for i := range p.shards {
		p.shards[i].clear()
	}
}

func (p *posIndex) LiveCount() uint64 {
	var total uint64
	for i := range p.shards {
		total += p.shards[i].liveEntries
	}
	return total
}

// Get looks up h without performing a 32-byte tile read.
// Callers must verify the 32-byte hash when needsVerify is true.
func (p *posIndex) Get(h utreexo.Hash) (packed uint64, needsVerify bool, found bool) {
	return p.shards[h[0]].get(h)
}

// GetVerified looks up h and confirms full 32-byte equality via readLeaf when needed.
func (p *posIndex) GetVerified(h utreexo.Hash, readLeaf leafReader) (uint64, bool, error) {
	packed, needsVerify, found := p.shards[h[0]].get(h)
	if !found {
		return 0, false, nil
	}
	if !needsVerify {
		return packed, true, nil
	}
	stored, err := readLeaf(unpackLeafPos(packed))
	if err != nil {
		return 0, false, err
	}
	if stored != h {
		return 0, false, nil
	}
	return packed, true, nil
}

// Insert adds (h, packed) to the appropriate shard.
func (p *posIndex) Insert(h utreexo.Hash, packed uint64, readLeaf leafReader) error {
	return p.shards[h[0]].insert(h, packed, readLeaf)
}

// Delete removes h from the appropriate shard after verifying via readLeaf.
func (p *posIndex) Delete(h utreexo.Hash, readLeaf leafReader) (bool, error) {
	return p.shards[h[0]].deleteKey(h, noExpectedPos, readLeaf)
}

// DeleteVerified removes h when the caller already confirmed h lives at expectedPos.
func (p *posIndex) DeleteVerified(h utreexo.Hash, expectedPos uint64) bool {
	ok, _ := p.shards[h[0]].deleteKey(h, expectedPos, nil)
	return ok
}

func nextPow2(n uint64) uint64 {
	if n <= 1 {
		return 1
	}
	return uint64(1) << bits.Len64(n-1)
}

// WriteSnapshot writes a CRC32C-verified sequential snapshot of all 256 shards
// (including overflow map entries) tagged with (gen, bestHash) to path atomically.
func (p *posIndex) WriteSnapshot(path string, gen uint64, bestHash [32]byte) error {
	tmpPath := path + ".tmp"
	f, err := os.OpenFile(tmpPath, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o600)
	if err != nil {
		return err
	}
	cleanup := true
	defer func() {
		if cleanup {
			_ = f.Close()
			_ = os.Remove(tmpPath)
		}
	}()

	bw := bufio.NewWriterSize(f, 1<<20)
	hasher := crc32.New(crc32cTable)
	mw := io.MultiWriter(bw, hasher)

	// File header: magic(4) + version(4) + gen(8) + bestHash(32) = 48 bytes.
	var hdr [48]byte
	binary.LittleEndian.PutUint32(hdr[0:4], posSnapshotMagic)
	binary.LittleEndian.PutUint32(hdr[4:8], posSnapshotVersion)
	binary.LittleEndian.PutUint64(hdr[8:16], gen)
	copy(hdr[16:48], bestHash[:])
	if _, err := mw.Write(hdr[:]); err != nil {
		return err
	}

	var shHdr [32]byte
	var ovEntry [40]byte
	for i := range p.shards {
		sh := &p.shards[i]
		binary.LittleEndian.PutUint64(shHdr[0:8], uint64(len(sh.slots)))
		binary.LittleEndian.PutUint64(shHdr[8:16], sh.count)
		binary.LittleEndian.PutUint64(shHdr[16:24], sh.liveEntries)
		binary.LittleEndian.PutUint64(shHdr[24:32], uint64(len(sh.overflow)))
		if _, err := mw.Write(shHdr[:]); err != nil {
			return err
		}

		// Write raw posSlot array directly in little-endian native layout on little-endian CPUs,
		// or encode cleanly. To stay 100% endian-safe and fast, write in 64 KB chunks.
		if err := writePosSlots(mw, sh.slots); err != nil {
			return err
		}

		for k, v := range sh.overflow {
			copy(ovEntry[0:32], k[:])
			binary.LittleEndian.PutUint64(ovEntry[32:40], v)
			if _, err := mw.Write(ovEntry[:]); err != nil {
				return err
			}
		}
	}

	var crcBuf [4]byte
	binary.LittleEndian.PutUint32(crcBuf[:], hasher.Sum32())
	if _, err := bw.Write(crcBuf[:]); err != nil {
		return err
	}
	if err := bw.Flush(); err != nil {
		return err
	}
	if err := f.Sync(); err != nil {
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, path); err != nil {
		return err
	}
	cleanup = false
	return nil
}

// ReadSnapshot loads a posIndex snapshot if it exists, matches (expectedGen, expectedBestHash),
// and passes CRC32C verification. Returns (loaded, error). Corrupt or stale
// snapshots return (false, nil) so callers cleanly fall back to crash rebuild.
func (p *posIndex) ReadSnapshot(path string, expectedGen uint64, expectedBestHash [32]byte) (bool, error) {
	f, err := os.Open(path)
	if err != nil {
		if os.IsNotExist(err) {
			return false, nil
		}
		return false, err
	}
	defer func() { _ = f.Close() }()

	br := bufio.NewReaderSize(f, 1<<20)
	hasher := crc32.New(crc32cTable)
	tr := io.TeeReader(br, hasher)

	var hdr [48]byte
	if _, err := io.ReadFull(tr, hdr[:]); err != nil {
		return false, nil
	}
	if binary.LittleEndian.Uint32(hdr[0:4]) != posSnapshotMagic ||
		binary.LittleEndian.Uint32(hdr[4:8]) != posSnapshotVersion {
		return false, nil
	}
	snapGen := binary.LittleEndian.Uint64(hdr[8:16])
	var snapHash [32]byte
	copy(snapHash[:], hdr[16:48])
	if snapGen != expectedGen || snapHash != expectedBestHash {
		return false, nil
	}

	var shards [posShardCount]posShard
	var shHdr [32]byte
	var ovEntry [40]byte
	for i := range shards {
		if _, err := io.ReadFull(tr, shHdr[:]); err != nil {
			return false, nil
		}
		numSlots := binary.LittleEndian.Uint64(shHdr[0:8])
		count := binary.LittleEndian.Uint64(shHdr[8:16])
		liveEntries := binary.LittleEndian.Uint64(shHdr[16:24])
		ovLen := binary.LittleEndian.Uint64(shHdr[24:32])

		if numSlots < posMinShardSlots || (numSlots&(numSlots-1)) != 0 || count > numSlots {
			return false, nil
		}
		slots := make([]posSlot, numSlots)
		if err := readPosSlots(tr, slots); err != nil {
			return false, nil
		}
		var ov map[utreexo.Hash]uint64
		if ovLen > 0 {
			ov = make(map[utreexo.Hash]uint64, ovLen)
			for j := uint64(0); j < ovLen; j++ {
				if _, err := io.ReadFull(tr, ovEntry[:]); err != nil {
					return false, nil
				}
				var k utreexo.Hash
				copy(k[:], ovEntry[0:32])
				ov[k] = binary.LittleEndian.Uint64(ovEntry[32:40])
			}
		}
		shards[i] = posShard{
			slots:       slots,
			count:       count,
			liveEntries: liveEntries,
			overflow:    ov,
		}
	}

	var crcBuf [4]byte
	if _, err := io.ReadFull(br, crcBuf[:]); err != nil {
		return false, nil
	}
	if binary.LittleEndian.Uint32(crcBuf[:]) != hasher.Sum32() {
		return false, nil
	}

	p.shards = shards
	return true, nil
}

// isLittleEndian reports whether the host CPU is little-endian.
func isLittleEndian() bool {
	var v uint16 = 1
	return *(*byte)(unsafe.Pointer(&v)) == 1
}

func writePosSlots(w io.Writer, slots []posSlot) error {
	if len(slots) == 0 {
		return nil
	}
	if isLittleEndian() && unsafe.Sizeof(posSlot{}) == 16 {
		b := unsafe.Slice((*byte)(unsafe.Pointer(&slots[0])), len(slots)*16)
		_, err := w.Write(b)
		return err
	}
	var buf [4096 * 16]byte
	for off := 0; off < len(slots); off += 4096 {
		end := min(off+4096, len(slots))
		n := end - off
		for j := 0; j < n; j++ {
			binary.LittleEndian.PutUint64(buf[j*16:], slots[off+j].tag)
			binary.LittleEndian.PutUint64(buf[j*16+8:], slots[off+j].val)
		}
		if _, err := w.Write(buf[:n*16]); err != nil {
			return err
		}
	}
	return nil
}

func readPosSlots(r io.Reader, slots []posSlot) error {
	if len(slots) == 0 {
		return nil
	}
	if isLittleEndian() && unsafe.Sizeof(posSlot{}) == 16 {
		b := unsafe.Slice((*byte)(unsafe.Pointer(&slots[0])), len(slots)*16)
		_, err := io.ReadFull(r, b)
		return err
	}
	var buf [4096 * 16]byte
	for off := 0; off < len(slots); off += 4096 {
		end := min(off+4096, len(slots))
		n := end - off
		if _, err := io.ReadFull(r, buf[:n*16]); err != nil {
			return err
		}
		for j := 0; j < n; j++ {
			slots[off+j] = posSlot{
				tag: binary.LittleEndian.Uint64(buf[j*16:]),
				val: binary.LittleEndian.Uint64(buf[j*16+8:]),
			}
		}
	}
	return nil
}
