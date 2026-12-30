package forest

import (
	"container/list"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"sync"

	"github.com/utreexo/utreexo"
)

// midChunkMemCost is the RAM footprint of one materialized Tier-1 subtree256 chunk (16 KiB).
const midChunkMemCost int64 = 16 << 10

// rootPosition63 returns the row-63 (DefaultForestRows) position of the root at
// row h for a forest with numLeaves leaves.
func rootPosition63(numLeaves uint64, row uint8) uint64 {
	if row == 0 {
		return numLeaves &^ 1
	}
	return (^uint64(0) << (64 - row)) | ((numLeaves >> row) &^ 1)
}

// startPositionAtRow63 returns the starting position of row r in row-63 space.
func startPositionAtRow63(row uint8) uint64 {
	if row == 0 {
		return 0
	}
	return ^uint64(0) << (64 - row)
}

// proofFragment represents a single proof hash tagged with its exact row-63
// logical position so fragments from all three tiers sort into canonical BIP-0181 order.
type proofFragment struct {
	pos  uint64
	hash utreexo.Hash
}

type cachedMidChunk struct {
	chunkID uint64
	ch      *subtree256
}

// midTree implements Tier 1 (forest rows 8..15): a bounded LRU cache of 256-tile
// chunks backed by row8_roots.dat on disk, with 1-live-tile inlining for
// completed chunks that decay to a single surviving tile.
//
// Chunk states:
//   - Dirty (uncommitted since last Flush, or all live chunks in NewMemory mode):
//     stored in dirty[c] (*subtree256, or nil tombstone shadowing disk). Never evicted.
//   - Pinned partial tail chunk: stored in tailChunk (when hasTailChunk) so
//     GetRoots() and tip appends never miss.
//   - Inline 1-live-tile completed chunk: stored in inlineTile[c] = localTile;
//     its sole live tile root equals top.levels[0][c] (0 LRU slots, 0 disk I/O).
//   - Clean multi-tile completed chunk: cached in cleanMap/lruList up to
//     maxCleanChunks; evicted LRU chunks reload on demand from a single <=8 KiB
//     ReadAt on row8_roots.dat.
type midTree struct {
	dbpath string // empty in NewMemory mode
	top    *topTree

	// Uncommitted chunk mutations since last Flush (or entire store in NewMemory).
	// A nil value is a tombstone indicating chunk c became empty since last Flush.
	dirty map[uint64]*subtree256

	// Committed partial rightmost chunk, pinned in RAM so GetRoots() never misses.
	tailChunkID  uint64
	tailChunk    *subtree256
	hasTailChunk bool

	// Committed and currently valid lengths of row8_roots.dat in tiles.
	// Undo may shrink validRow8Len below committedRow8Len before Flush so stale
	// truncated chunks on disk are never reloaded.
	committedRow8Len uint64
	validRow8Len     uint64

	// cacheMu protects cleanMap, lruList, inlineTile, row8File, and evictedAny
	// so concurrent f.mu.RLock() readers and BulkWindow Pass-2 workers are race-free.
	cacheMu        sync.Mutex
	maxCleanChunks int // <= 0 means unbounded (used in NewMemory mode)
	cleanMap       map[uint64]*list.Element
	lruList        *list.List // front = MRU, back = LRU to evict
	inlineTile     map[uint64]uint8
	row8File       *os.File
	evictedAny     bool
}

func (m *midTree) init(dbpath string, maxMemory int64, top *topTree) {
	m.dbpath = dbpath
	m.top = top
	m.dirty = make(map[uint64]*subtree256)
	if dbpath != "" {
		maxChunks := int(maxMemory / midChunkMemCost)
		if maxChunks < 1 {
			maxChunks = 1
		}
		m.maxCleanChunks = maxChunks
		m.cleanMap = make(map[uint64]*list.Element)
		m.lruList = list.New()
		m.inlineTile = make(map[uint64]uint8)
	}
}

func makeSingleTileChunk(localTile uint8, h utreexo.Hash) *subtree256 {
	ch := new(subtree256)
	ch.setLeaf(localTile, h)
	ch.rebuildAll()
	return ch
}

func (m *midTree) closeRow8File() error {
	m.cacheMu.Lock()
	defer m.cacheMu.Unlock()
	if m.row8File == nil {
		return nil
	}
	err := m.row8File.Close()
	m.row8File = nil
	return err
}

func (m *midTree) openRow8FileLocked() (*os.File, error) {
	if m.row8File != nil {
		return m.row8File, nil
	}
	f, err := os.Open(filepath.Join(m.dbpath, row8RootsFileName))
	if err != nil {
		return nil, err
	}
	m.row8File = f
	return f, nil
}

func (m *midTree) hasEvictions() bool {
	if m.dbpath == "" {
		return false
	}
	m.cacheMu.Lock()
	ev := m.evictedAny
	m.cacheMu.Unlock()
	return ev
}

// dirtyBytes returns the RAM footprint of uncommitted non-tail dirty chunks.
// Excludes the active partial tail chunk (>= numFullChunks) so single-chunk
// uncommitted updates don't skew FlushNeeded thresholds.
func (m *midTree) dirtyBytes(numFullChunks uint64) int64 {
	var n int64
	for cid, ch := range m.dirty {
		if ch != nil && cid < numFullChunks {
			n++
		}
	}
	return n * midChunkMemCost
}

func (m *midTree) insertCleanLocked(c uint64, ch *subtree256) {
	if el, ok := m.cleanMap[c]; ok {
		el.Value.(*cachedMidChunk).ch = ch
		m.lruList.MoveToFront(el)
		return
	}
	el := m.lruList.PushFront(&cachedMidChunk{chunkID: c, ch: ch})
	m.cleanMap[c] = el
	for m.maxCleanChunks > 0 && len(m.cleanMap) > m.maxCleanChunks {
		back := m.lruList.Back()
		victim := back.Value.(*cachedMidChunk)
		m.lruList.Remove(back)
		delete(m.cleanMap, victim.chunkID)
		m.evictedAny = true
	}
}

func (m *midTree) removeCleanAndInlineLocked(c uint64) {
	if el, ok := m.cleanMap[c]; ok {
		m.lruList.Remove(el)
		delete(m.cleanMap, c)
	}
	delete(m.inlineTile, c)
}

// isInlineOneTile reports whether completed chunk c is currently tracked as a
// clean 1-live-tile inline chunk (not overridden by dirty or tailChunk).
// Safe for concurrent callers holding f.mu.RLock().
func (m *midTree) isInlineOneTile(c uint64) (localTile uint8, h utreexo.Hash, ok bool) {
	if _, isDirty := m.dirty[c]; isDirty {
		return 0, emptyHash, false
	}
	if m.hasTailChunk && c == m.tailChunkID {
		return 0, emptyHash, false
	}
	if m.dbpath == "" {
		return 0, emptyHash, false
	}
	m.cacheMu.Lock()
	lt, exists := m.inlineTile[c]
	m.cacheMu.Unlock()
	if !exists {
		return 0, emptyHash, false
	}
	return lt, m.top.levels[0][c], true
}

// getTailChunk returns the active partial tail chunk c without performing disk I/O.
func (m *midTree) getTailChunk(c uint64) *subtree256 {
	if ch, ok := m.dirty[c]; ok {
		return ch
	}
	if m.hasTailChunk && c == m.tailChunkID {
		return m.tailChunk
	}
	ch, _ := m.getChunk(c)
	return ch
}

// getChunk returns chunk c or nil if out of range or empty, loading from
// row8_roots.dat on an LRU cache miss. Safe under f.mu.RLock().
func (m *midTree) getChunk(c uint64) (*subtree256, error) {
	if ch, ok := m.dirty[c]; ok {
		return ch, nil
	}
	if m.hasTailChunk && c == m.tailChunkID {
		return m.tailChunk, nil
	}
	if m.dbpath == "" {
		return nil, nil
	}

	m.cacheMu.Lock()
	if el, ok := m.cleanMap[c]; ok {
		m.lruList.MoveToFront(el)
		ch := el.Value.(*cachedMidChunk).ch
		m.cacheMu.Unlock()
		return ch, nil
	}
	if lt, ok := m.inlineTile[c]; ok {
		m.cacheMu.Unlock()
		return makeSingleTileChunk(lt, m.top.levels[0][c]), nil
	}
	startTile := c << tileRows
	if startTile >= m.validRow8Len {
		m.cacheMu.Unlock()
		return nil, nil
	}
	endTile := min(startTile+tileLeaves, m.validRow8Len)
	isComplete := c < (m.validRow8Len >> tileRows)
	rf, err := m.openRow8FileLocked()
	m.cacheMu.Unlock()
	if err != nil {
		return nil, fmt.Errorf("open %s for chunk %d: %w", row8RootsFileName, c, err)
	}

	nTiles := int(endTile - startTile)
	var raw [tileLeaves * 32]byte
	buf := raw[:nTiles*32]
	if _, err := rf.ReadAt(buf, int64(startTile)*32); err != nil {
		return nil, fmt.Errorf("read %s chunk %d: %w", row8RootsFileName, c, err)
	}

	liveCount := 0
	var singleLocal uint8
	var singleHash utreexo.Hash
	for i := 0; i < nTiles; i++ {
		off := i * 32
		h := *(*utreexo.Hash)(buf[off : off+32])
		if h != emptyHash {
			liveCount++
			singleLocal = uint8(i)
			singleHash = h
		}
	}
	if liveCount == 0 {
		return nil, nil
	}
	if liveCount == 1 && isComplete {
		m.cacheMu.Lock()
		if _, inClean := m.cleanMap[c]; !inClean {
			m.inlineTile[c] = singleLocal
		}
		m.cacheMu.Unlock()
		return makeSingleTileChunk(singleLocal, singleHash), nil
	}

	ch := new(subtree256)
	for i := 0; i < nTiles; i++ {
		off := i * 32
		h := *(*utreexo.Hash)(buf[off : off+32])
		if h != emptyHash {
			ch.setLeaf(uint8(i), h)
		}
	}
	ch.rebuildAll()

	m.cacheMu.Lock()
	if el, ok := m.cleanMap[c]; ok {
		m.lruList.MoveToFront(el)
		ch = el.Value.(*cachedMidChunk).ch
	} else {
		m.insertCleanLocked(c, ch)
	}
	m.cacheMu.Unlock()
	return ch, nil
}

// loadChunkInto copies chunk c into dst without mutating the LRU cache (used by
// BulkWindow Pass 2 workers so linear IBD scans don't thrash the LRU).
// Returns (true, nil) if chunk c is non-empty, (false, nil) if empty.
func (m *midTree) loadChunkInto(c uint64, dst *subtree256) (bool, error) {
	if ch, ok := m.dirty[c]; ok {
		if ch == nil {
			return false, nil
		}
		*dst = *ch
		return true, nil
	}
	if m.hasTailChunk && c == m.tailChunkID {
		if m.tailChunk == nil {
			return false, nil
		}
		*dst = *m.tailChunk
		return true, nil
	}
	if m.dbpath == "" {
		return false, nil
	}

	m.cacheMu.Lock()
	if el, ok := m.cleanMap[c]; ok {
		*dst = *el.Value.(*cachedMidChunk).ch
		m.cacheMu.Unlock()
		return true, nil
	}
	if lt, ok := m.inlineTile[c]; ok {
		m.cacheMu.Unlock()
		dst.reset()
		dst.setLeaf(lt, m.top.levels[0][c])
		dst.rebuildAll()
		return true, nil
	}
	startTile := c << tileRows
	if startTile >= m.validRow8Len {
		m.cacheMu.Unlock()
		return false, nil
	}
	endTile := min(startTile+tileLeaves, m.validRow8Len)
	rf, err := m.openRow8FileLocked()
	m.cacheMu.Unlock()
	if err != nil {
		return false, fmt.Errorf("open %s for chunk %d: %w", row8RootsFileName, c, err)
	}

	nTiles := int(endTile - startTile)
	var raw [tileLeaves * 32]byte
	buf := raw[:nTiles*32]
	if _, err := rf.ReadAt(buf, int64(startTile)*32); err != nil {
		return false, fmt.Errorf("read %s chunk %d: %w", row8RootsFileName, c, err)
	}

	dst.reset()
	hasAny := false
	for i := 0; i < nTiles; i++ {
		off := i * 32
		h := *(*utreexo.Hash)(buf[off : off+32])
		if h != emptyHash {
			dst.setLeaf(uint8(i), h)
			hasAny = true
		}
	}
	if !hasAny {
		return false, nil
	}
	dst.rebuildAll()
	return true, nil
}

// getOrPromoteDirty ensures chunk c is resident and mutable in m.dirty.
// Caller must hold f.mu.Lock(). If allocIfEmpty is false and chunk c is empty,
// returns (nil, nil) without allocating.
func (m *midTree) getOrPromoteDirty(c uint64, allocIfEmpty bool) (*subtree256, error) {
	if ch, ok := m.dirty[c]; ok {
		if ch == nil && allocIfEmpty {
			ch = new(subtree256)
			m.dirty[c] = ch
		}
		return ch, nil
	}
	if m.hasTailChunk && c == m.tailChunkID {
		ch := m.tailChunk
		m.tailChunk = nil
		m.hasTailChunk = false
		if ch == nil {
			if !allocIfEmpty {
				return nil, nil
			}
			ch = new(subtree256)
		}
		m.dirty[c] = ch
		return ch, nil
	}
	if m.dbpath != "" {
		m.cacheMu.Lock()
		if el, ok := m.cleanMap[c]; ok {
			ch := el.Value.(*cachedMidChunk).ch
			m.lruList.Remove(el)
			delete(m.cleanMap, c)
			m.cacheMu.Unlock()
			m.dirty[c] = ch
			return ch, nil
		}
		if lt, ok := m.inlineTile[c]; ok {
			delete(m.inlineTile, c)
			m.cacheMu.Unlock()
			ch := makeSingleTileChunk(lt, m.top.levels[0][c])
			m.dirty[c] = ch
			return ch, nil
		}
		startTile := c << tileRows
		hasDisk := startTile < m.validRow8Len
		var endTile uint64
		var rf *os.File
		var err error
		if hasDisk {
			endTile = min(startTile+tileLeaves, m.validRow8Len)
			rf, err = m.openRow8FileLocked()
		}
		m.cacheMu.Unlock()
		if err != nil {
			return nil, fmt.Errorf("open %s for chunk %d: %w", row8RootsFileName, c, err)
		}
		if hasDisk {
			nTiles := int(endTile - startTile)
			var raw [tileLeaves * 32]byte
			buf := raw[:nTiles*32]
			if _, err := rf.ReadAt(buf, int64(startTile)*32); err != nil {
				return nil, fmt.Errorf("read %s chunk %d: %w", row8RootsFileName, c, err)
			}
			hasAny := false
			for i := 0; i < nTiles; i++ {
				off := i * 32
				if *(*utreexo.Hash)(buf[off : off+32]) != emptyHash {
					hasAny = true
					break
				}
			}
			if hasAny {
				ch := new(subtree256)
				for i := 0; i < nTiles; i++ {
					off := i * 32
					h := *(*utreexo.Hash)(buf[off : off+32])
					if h != emptyHash {
						ch.setLeaf(uint8(i), h)
					}
				}
				ch.rebuildAll()
				m.dirty[c] = ch
				return ch, nil
			}
		}
	}

	if !allocIfEmpty {
		return nil, nil
	}
	ch := new(subtree256)
	m.dirty[c] = ch
	return ch, nil
}

// markDirtyEmpty records that chunk c became completely empty since the last Flush.
// Caller must hold f.mu.Lock().
func (m *midTree) markDirtyEmpty(c uint64) {
	if m.hasTailChunk && c == m.tailChunkID {
		m.tailChunk = nil
		m.hasTailChunk = false
	}
	if m.dbpath != "" {
		m.cacheMu.Lock()
		m.removeCleanAndInlineLocked(c)
		m.cacheMu.Unlock()
		if (c << tileRows) < m.validRow8Len {
			m.dirty[c] = nil
		} else {
			delete(m.dirty, c)
		}
		return
	}
	delete(m.dirty, c)
}

// putDirty installs ch as the uncommitted state of chunk c (taking ownership of ch).
// Caller must hold f.mu.Lock().
func (m *midTree) putDirty(c uint64, ch *subtree256) {
	if ch == nil || ch.isEmpty() {
		m.markDirtyEmpty(c)
		return
	}
	if m.hasTailChunk && c == m.tailChunkID {
		m.tailChunk = nil
		m.hasTailChunk = false
	}
	if m.dbpath != "" {
		m.cacheMu.Lock()
		m.removeCleanAndInlineLocked(c)
		m.cacheMu.Unlock()
	}
	m.dirty[c] = ch
}

// setTileRoot updates tileID's row-8 root in its Tier-1 chunk and returns the
// chunk's updated row-16 root hash. Empty chunks are freed.
func (m *midTree) setTileRoot(tileID uint64, root utreexo.Hash) (utreexo.Hash, error) {
	c := tileID >> tileRows
	localTile := uint8(tileID & (tileLeaves - 1))

	if root == emptyHash {
		// Fast path: if chunk is clean 1-live-tile inline at a different tile,
		// clearing an already-empty tile is a no-op with 0 disk I/O!
		if lt, h, isInline := m.isInlineOneTile(c); isInline && lt != localTile {
			return h, nil
		}
		ch, err := m.getOrPromoteDirty(c, false)
		if err != nil {
			return emptyHash, err
		}
		if ch == nil {
			return emptyHash, nil
		}
		if !ch.m0.has(localTile) {
			return ch.root(), nil
		}
		ch.setLeaf(localTile, emptyHash)
		var dirty mask256
		dirty.set(localTile)
		ch.updateDirty(dirty)
		if ch.isEmpty() {
			m.markDirtyEmpty(c)
			return emptyHash, nil
		}
		return ch.root(), nil
	}

	ch, err := m.getOrPromoteDirty(c, true)
	if err != nil {
		return emptyHash, err
	}
	ch.setLeaf(localTile, root)
	var dirty mask256
	dirty.set(localTile)
	ch.updateDirty(dirty)
	return ch.root(), nil
}

// tileRoot returns the row-8 root hash of tileID, or emptyHash if absent/empty.
// Safe under f.mu.RLock(). On an LRU miss, reads only the 32-byte entry from
// row8_roots.dat so inline tile lookups don't thrash the chunk LRU cache.
func (m *midTree) tileRoot(tileID uint64) (utreexo.Hash, error) {
	c := tileID >> tileRows
	localTile := uint8(tileID & (tileLeaves - 1))

	if ch, ok := m.dirty[c]; ok {
		if ch == nil {
			return emptyHash, nil
		}
		return ch.leafHash(localTile), nil
	}
	if m.hasTailChunk && c == m.tailChunkID {
		if m.tailChunk == nil {
			return emptyHash, nil
		}
		return m.tailChunk.leafHash(localTile), nil
	}
	if m.dbpath == "" {
		return emptyHash, nil
	}

	m.cacheMu.Lock()
	if lt, ok := m.inlineTile[c]; ok {
		m.cacheMu.Unlock()
		if lt == localTile {
			return m.top.levels[0][c], nil
		}
		return emptyHash, nil
	}
	if el, ok := m.cleanMap[c]; ok {
		m.lruList.MoveToFront(el)
		h := el.Value.(*cachedMidChunk).ch.leafHash(localTile)
		m.cacheMu.Unlock()
		return h, nil
	}
	if tileID >= m.validRow8Len {
		m.cacheMu.Unlock()
		return emptyHash, nil
	}
	rf, err := m.openRow8FileLocked()
	m.cacheMu.Unlock()
	if err != nil {
		return emptyHash, fmt.Errorf("open %s for tile %d: %w", row8RootsFileName, tileID, err)
	}

	var h utreexo.Hash
	if _, err := rf.ReadAt(h[:], int64(tileID)*32); err != nil {
		return emptyHash, fmt.Errorf("read %s tile %d: %w", row8RootsFileName, tileID, err)
	}
	return h, nil
}

// truncateToTiles discards any tile slots >= numTiles (used on Undo).
// Caller must hold f.mu.Lock().
func (m *midTree) truncateToTiles(numTiles uint64) error {
	if numTiles == 0 {
		clear(m.dirty)
		m.tailChunk = nil
		m.hasTailChunk = false
		if m.dbpath != "" {
			m.cacheMu.Lock()
			clear(m.cleanMap)
			m.lruList.Init()
			clear(m.inlineTile)
			m.cacheMu.Unlock()
			m.validRow8Len = 0
		}
		return nil
	}

	lastChunk := numTiles >> tileRows
	remTiles := uint16(numTiles & (tileLeaves - 1))

	if remTiles > 0 {
		// Promote lastChunk BEFORE shrinking validRow8Len so an evicted chunk
		// can still load its surviving [0..remTiles-1] tile roots from disk.
		ch, err := m.getOrPromoteDirty(lastChunk, false)
		if err != nil {
			return err
		}
		if ch != nil {
			ch.m0.clearFrom(remTiles)
			if ch.m0.isEmpty() {
				m.markDirtyEmpty(lastChunk)
			} else {
				ch.rebuildAll()
			}
		}
	}

	dropFrom := lastChunk
	if remTiles > 0 {
		dropFrom = lastChunk + 1
	}

	for cid := range m.dirty {
		if cid >= dropFrom {
			delete(m.dirty, cid)
		}
	}
	if m.hasTailChunk && m.tailChunkID >= dropFrom {
		m.tailChunk = nil
		m.hasTailChunk = false
	}
	if m.dbpath != "" {
		m.cacheMu.Lock()
		for cid, el := range m.cleanMap {
			if cid >= dropFrom {
				m.lruList.Remove(el)
				delete(m.cleanMap, cid)
			}
		}
		for cid := range m.inlineTile {
			if cid >= dropFrom {
				delete(m.inlineTile, cid)
			}
		}
		m.cacheMu.Unlock()
		if numTiles < m.validRow8Len {
			m.validRow8Len = numTiles
		}
	}
	return nil
}

// commitFlushed promotes committed dirty chunks into the bounded LRU cache or
// 1-live-tile inline table after Flush Step 4 durably commits row8_roots.dat
// and meta.dat. Caller must hold f.mu.Lock().
func (m *midTree) commitFlushed(numFullTiles uint64) {
	if m.dbpath == "" {
		return
	}
	numFullChunks := numFullTiles >> tileRows
	hasTail := (numFullTiles & (tileLeaves - 1)) != 0

	m.cacheMu.Lock()
	defer m.cacheMu.Unlock()

	// If a previously pinned partial tail chunk crossed into completed status
	// without entering m.dirty (e.g., completed via empty trailing tiles),
	// promote it into inlineTile or cleanMap now.
	if m.hasTailChunk && m.tailChunkID < numFullChunks {
		if _, isDirty := m.dirty[m.tailChunkID]; !isDirty {
			cid := m.tailChunkID
			ch := m.tailChunk
			if ch == nil || ch.isEmpty() {
				m.removeCleanAndInlineLocked(cid)
			} else if ch.m0.count() == 1 {
				m.removeCleanAndInlineLocked(cid)
				m.inlineTile[cid] = uint8(ch.m0.firstSet())
			} else {
				delete(m.inlineTile, cid)
				m.insertCleanLocked(cid, ch)
			}
		}
		m.tailChunk = nil
		m.hasTailChunk = false
	}

	// Update pinned partial tail chunk.
	if !hasTail {
		m.tailChunk = nil
		m.hasTailChunk = false
	} else {
		newTailCID := numFullChunks
		if ch, isDirty := m.dirty[newTailCID]; isDirty {
			m.tailChunkID = newTailCID
			m.tailChunk = ch
			m.hasTailChunk = true
			delete(m.dirty, newTailCID)
		} else if !m.hasTailChunk || m.tailChunkID != newTailCID {
			m.tailChunkID = newTailCID
			m.tailChunk = nil
			m.hasTailChunk = true
		}
	}

	// Purge any stale clean/inline entries >= numFullChunks (e.g., after Undo).
	for cid, el := range m.cleanMap {
		if cid >= numFullChunks {
			m.lruList.Remove(el)
			delete(m.cleanMap, cid)
		}
	}
	for cid := range m.inlineTile {
		if cid >= numFullChunks {
			delete(m.inlineTile, cid)
		}
	}

	// Promote remaining dirty completed chunks in ascending chunkID order so
	// newer/higher chunks land at the MRU front if len(dirty) > maxCleanChunks.
	dirtyIDs := make([]uint64, 0, len(m.dirty))
	for cid := range m.dirty {
		if cid < numFullChunks {
			dirtyIDs = append(dirtyIDs, cid)
		}
	}
	slices.Sort(dirtyIDs)

	for _, cid := range dirtyIDs {
		ch := m.dirty[cid]
		if ch == nil || ch.isEmpty() {
			m.removeCleanAndInlineLocked(cid)
			continue
		}
		if ch.m0.count() == 1 {
			// 1-live-tile inline optimization: drop 16 KiB subtree256 and read
			// its sole tile root directly from top.levels[0][cid] on demand.
			m.removeCleanAndInlineLocked(cid)
			m.inlineTile[cid] = uint8(ch.m0.firstSet())
			continue
		}
		delete(m.inlineTile, cid)
		m.insertCleanLocked(cid, ch)
	}

	clear(m.dirty)
	m.committedRow8Len = numFullTiles
	m.validRow8Len = numFullTiles
}

// warmFromRow8OnOpen initializes row8_roots.dat backing on Open, loads the
// pinned partial tail chunk, and warms newest completed chunks up to
// maxCleanChunks without reading the entire file when the forest exceeds budget.
func (m *midTree) warmFromRow8OnOpen(pool *workerPool, row8Len uint64) error {
	m.committedRow8Len = row8Len
	m.validRow8Len = row8Len
	if row8Len == 0 {
		return nil
	}

	m.cacheMu.Lock()
	rf, err := m.openRow8FileLocked()
	m.cacheMu.Unlock()
	if err != nil {
		return fmt.Errorf("open %s: %w", row8RootsFileName, err)
	}
	info, err := rf.Stat()
	if err != nil {
		return fmt.Errorf("stat %s: %w", row8RootsFileName, err)
	}
	if uint64(info.Size()) < row8Len*32 {
		return fmt.Errorf("%s truncated: %d < %d", row8RootsFileName, info.Size(), row8Len*32)
	}

	numFullChunks := row8Len >> tileRows
	tailRem := row8Len & (tileLeaves - 1)

	// 1. Load pinned partial rightmost tail chunk (if any).
	if tailRem != 0 {
		tailStartTile := numFullChunks << tileRows
		var raw [tileLeaves * 32]byte
		buf := raw[:int(tailRem)*32]
		if _, err := rf.ReadAt(buf, int64(tailStartTile)*32); err != nil {
			return fmt.Errorf("read %s tail chunk %d: %w", row8RootsFileName, numFullChunks, err)
		}
		var ch *subtree256
		for i := 0; i < int(tailRem); i++ {
			off := i * 32
			h := *(*utreexo.Hash)(buf[off : off+32])
			if h != emptyHash {
				if ch == nil {
					ch = new(subtree256)
				}
				ch.setLeaf(uint8(i), h)
			}
		}
		if ch != nil {
			ch.rebuildAll()
		}
		m.tailChunkID = numFullChunks
		m.tailChunk = ch
		m.hasTailChunk = true
	}

	if numFullChunks == 0 {
		return nil
	}

	type builtChunk struct {
		ch          *subtree256
		isInline    bool
		inlineLocal uint8
	}

	// 2. Warm newest completed chunks up to maxCleanChunks from right to left.
	winMax := uint64(m.maxCleanChunks) * 2
	if winMax < 16 {
		winMax = 16
	}
	if winMax > 256 {
		winMax = 256
	}

	var readBuf []byte
	cursor := numFullChunks
	for cursor > 0 {
		m.cacheMu.Lock()
		full := m.maxCleanChunks > 0 && len(m.cleanMap) >= m.maxCleanChunks
		m.cacheMu.Unlock()
		if full {
			m.cacheMu.Lock()
			m.evictedAny = true
			m.cacheMu.Unlock()
			break
		}

		winLen := min(cursor, winMax)
		winStart := cursor - winLen
		wantBytes := int(winLen) * tileLeaves * 32
		if cap(readBuf) < wantBytes {
			readBuf = make([]byte, wantBytes)
		} else {
			readBuf = readBuf[:wantBytes]
		}
		if _, err := rf.ReadAt(readBuf, int64(winStart<<tileRows)*32); err != nil {
			return fmt.Errorf("read %s chunks [%d..%d): %w", row8RootsFileName, winStart, cursor, err)
		}

		built := make([]builtChunk, int(winLen))
		pool.parallelFor(int(winLen), 4, func(_ int, i int) {
			chunkBuf := readBuf[i*tileLeaves*32 : (i+1)*tileLeaves*32]
			liveCount := 0
			var singleLocal uint8
			for t := 0; t < tileLeaves; t++ {
				off := t * 32
				if *(*utreexo.Hash)(chunkBuf[off : off+32]) != emptyHash {
					liveCount++
					singleLocal = uint8(t)
				}
			}
			if liveCount == 0 {
				return
			}
			if liveCount == 1 {
				built[i] = builtChunk{isInline: true, inlineLocal: singleLocal}
				return
			}
			ch := new(subtree256)
			for t := 0; t < tileLeaves; t++ {
				off := t * 32
				h := *(*utreexo.Hash)(chunkBuf[off : off+32])
				if h != emptyHash {
					ch.setLeaf(uint8(t), h)
				}
			}
			ch.rebuildAll()
			built[i] = builtChunk{ch: ch}
		})

		// Insert newest-to-oldest at the back of lruList so newest chunks sit at
		// the MRU front; stop early as soon as cleanMap reaches maxCleanChunks.
		m.cacheMu.Lock()
		stoppedEarly := false
		for i := int(winLen) - 1; i >= 0; i-- {
			cid := winStart + uint64(i)
			bc := built[i]
			if bc.isInline {
				m.inlineTile[cid] = bc.inlineLocal
				continue
			}
			if bc.ch == nil {
				continue
			}
			if m.maxCleanChunks > 0 && len(m.cleanMap) >= m.maxCleanChunks {
				m.evictedAny = true
				stoppedEarly = true
				break
			}
			el := m.lruList.PushBack(&cachedMidChunk{chunkID: cid, ch: bc.ch})
			m.cleanMap[cid] = el
		}
		m.cacheMu.Unlock()
		if stoppedEarly {
			break
		}
		cursor = winStart
	}

	return nil
}

// topTree implements Tier 2 (forest rows 16..63, dynamically sized).
// Level l corresponds to forest row (16 + l), holding numChunks >> l complete nodes.
// Each level has a companion nonEmpty bitset so move-ups never compare 32-byte hashes.
type topTree struct {
	numChunks uint64
	levels    [48][]utreexo.Hash // levels[l] = forest row 16+l
	nonEmpty  [48][]uint64       // 1 bit per node at forest row 16+l
}

// clone returns an independent deep copy of t so Pass 3 can advance a working
// topTree without mutating Forest.top until the window commits atomically.
func (t *topTree) clone() topTree {
	out := topTree{numChunks: t.numChunks}
	for l := 0; l < 48; l++ {
		if len(t.levels[l]) > 0 {
			out.levels[l] = make([]utreexo.Hash, len(t.levels[l]))
			copy(out.levels[l], t.levels[l])
		}
		if len(t.nonEmpty[l]) > 0 {
			out.nonEmpty[l] = make([]uint64, len(t.nonEmpty[l]))
			copy(out.nonEmpty[l], t.nonEmpty[l])
		}
	}
	return out
}

func (t *topTree) isLive(level uint8, idx uint64) bool {
	if idx >= (t.numChunks >> level) {
		return false
	}
	return (t.nonEmpty[level][idx>>6]>>(idx&63))&1 != 0
}

func (t *topTree) setBit(level uint8, idx uint64, live bool) {
	w := idx >> 6
	bit := uint64(1) << (idx & 63)
	if live {
		t.nonEmpty[level][w] |= bit
	} else {
		t.nonEmpty[level][w] &^= bit
	}
}

func (t *topTree) ensureLevelLen(level uint8, wantLen uint64) {
	if uint64(len(t.levels[level])) < wantLen {
		if uint64(cap(t.levels[level])) >= wantLen {
			t.levels[level] = t.levels[level][:wantLen]
		} else {
			newCap := cap(t.levels[level]) * 2
			if uint64(newCap) < wantLen {
				newCap = int(wantLen)
			}
			if newCap < 16 {
				newCap = 16
			}
			grown := make([]utreexo.Hash, wantLen, newCap)
			copy(grown, t.levels[level])
			t.levels[level] = grown
		}
	}
	wantWords := (wantLen + 63) >> 6
	if uint64(len(t.nonEmpty[level])) < wantWords {
		if uint64(cap(t.nonEmpty[level])) >= wantWords {
			oldLen := len(t.nonEmpty[level])
			t.nonEmpty[level] = t.nonEmpty[level][:wantWords]
			clear(t.nonEmpty[level][oldLen:])
		} else {
			newCap := cap(t.nonEmpty[level]) * 2
			if uint64(newCap) < wantWords {
				newCap = int(wantWords)
			}
			if newCap < 4 {
				newCap = 4
			}
			grown := make([]uint64, wantWords, newCap)
			copy(grown, t.nonEmpty[level])
			t.nonEmpty[level] = grown
		}
	}
}

// appendChunk appends a newly completed 65,536-leaf chunk root at index t.numChunks
// and merges upward along trailing 1-bits of the previous numChunks.
func (t *topTree) appendChunk(root utreexo.Hash) {
	idx := t.numChunks
	t.numChunks++

	curHash := root
	curLive := root != emptyHash

	for l := uint8(0); ; l++ {
		t.ensureLevelLen(l, idx+1)
		t.levels[l][idx] = curHash
		t.setBit(l, idx, curLive)

		if idx&1 == 0 {
			// Left child: becomes the new root at level l.
			break
		}
		// Right child: merge with left sibling (idx - 1).
		leftIdx := idx - 1
		leftLive := t.isLive(l, leftIdx)
		if leftLive && curLive {
			curHash = parentHashNonEmpty(t.levels[l][leftIdx], curHash)
			curLive = true
		} else if leftLive {
			curHash = t.levels[l][leftIdx]
			curLive = true
		} else if curLive {
			// curHash unchanged
		} else {
			curHash = emptyHash
			curLive = false
		}
		idx >>= 1
	}
}

// updateChunk updates an existing completed chunk c (< t.numChunks) and rehashes
// up to its owning Tier-2 root.
func (t *topTree) updateChunk(c uint64, root utreexo.Hash) {
	curHash := root
	curLive := root != emptyHash
	idx := c

	for l := uint8(0); ; l++ {
		t.levels[l][idx] = curHash
		t.setBit(l, idx, curLive)

		sib := idx ^ 1
		if sib >= (t.numChunks >> l) {
			// Reached the Tier-2 root covering chunk c.
			break
		}

		sibLive := t.isLive(l, sib)
		if curLive && sibLive {
			if idx&1 == 0 {
				curHash = parentHashNonEmpty(curHash, t.levels[l][sib])
			} else {
				curHash = parentHashNonEmpty(t.levels[l][sib], curHash)
			}
			curLive = true
		} else if curLive {
			// curHash moves up unchanged
		} else if sibLive {
			curHash = t.levels[l][sib]
			curLive = true
		} else {
			curHash = emptyHash
			curLive = false
		}
		idx >>= 1
	}
}

// updateChunksBatch updates all non-append chunk events in evs (sorted in
// strictly ascending chunkID order, all < t.numChunks) bottom-up level by
// level, deduplicating shared ancestors and batching independent sibling pairs
// into multi-buffer SIMD SHA-512/256.
func (t *topTree) updateChunksBatch(
	evs []bulkT2Event,
	dirtyCur, dirtyNext, hashParents *[]uint64,
) {
	cur := (*dirtyCur)[:0]
	for _, ev := range evs {
		if !ev.hasUpdate || ev.isAppend {
			continue
		}
		cid := ev.chunkID
		t.levels[0][cid] = ev.newRoot
		t.setBit(0, cid, ev.newRoot != emptyHash)
		cur = append(cur, cid)
	}
	if len(cur) == 0 {
		*dirtyCur = cur
		return
	}
	if len(cur) == 1 {
		// Single chunk update: walk straight up without slice overhead.
		idx := cur[0]
		curHash := t.levels[0][idx]
		curLive := curHash != emptyHash
		for l := uint8(0); ; l++ {
			sib := idx ^ 1
			if sib >= (t.numChunks >> l) {
				break
			}
			sibLive := t.isLive(l, sib)
			if curLive && sibLive {
				if idx&1 == 0 {
					curHash = parentHashNonEmpty(curHash, t.levels[l][sib])
				} else {
					curHash = parentHashNonEmpty(t.levels[l][sib], curHash)
				}
				curLive = true
			} else if sibLive {
				curHash = t.levels[l][sib]
				curLive = true
			} else if !curLive {
				curHash = emptyHash
			}
			idx >>= 1
			t.levels[l+1][idx] = curHash
			t.setBit(l+1, idx, curLive)
		}
		*dirtyCur = cur[:0]
		return
	}

	next := (*dirtyNext)[:0]
	hp := (*hashParents)[:0]

	for l := uint8(0); len(cur) > 0; l++ {
		levelLen := t.numChunks >> l
		next = next[:0]
		hp = hp[:0]

		hasPrev := false
		var prevP uint64
		for _, idx := range cur {
			if (idx ^ 1) >= levelLen {
				// Reached Tier-2 root at level l.
				continue
			}
			p := idx >> 1
			if hasPrev && p == prevP {
				continue
			}
			hasPrev = true
			prevP = p

			lIdx := p << 1
			rIdx := lIdx | 1
			lLive := t.isLive(l, lIdx)
			rLive := t.isLive(l, rIdx)
			if lLive && rLive {
				hp = append(hp, p)
				t.setBit(l+1, p, true)
			} else if lLive {
				t.levels[l+1][p] = t.levels[l][lIdx]
				t.setBit(l+1, p, true)
			} else if rLive {
				t.levels[l+1][p] = t.levels[l][rIdx]
				t.setBit(l+1, p, true)
			} else {
				t.levels[l+1][p] = emptyHash
				t.setBit(l+1, p, false)
			}
			next = append(next, p)
		}

		if len(hp) > 0 {
			parentHashBatchLevels(t.levels[l], t.levels[l+1], hp)
		}
		cur, next = next, cur[:0]
	}

	*dirtyCur = cur[:0]
	*dirtyNext = next[:0]
	*hashParents = hp[:0]
}

// truncate shrinks Tier 2 to newNumChunks (<= t.numChunks), used by Undo.
func (t *topTree) truncate(newNumChunks uint64) {
	if newNumChunks >= t.numChunks {
		return
	}
	t.numChunks = newNumChunks
	for l := uint8(0); l < 48; l++ {
		newLen := newNumChunks >> l
		if uint64(len(t.levels[l])) > newLen {
			t.levels[l] = t.levels[l][:newLen]
		}
		newWords := (newLen + 63) >> 6
		if uint64(len(t.nonEmpty[l])) > newWords {
			t.nonEmpty[l] = t.nonEmpty[l][:newWords]
		}
		if newLen > 0 {
			rem := newLen & 63
			if rem != 0 {
				t.nonEmpty[l][newWords-1] &= (uint64(1) << rem) - 1
			}
		}
		if newLen == 0 && len(t.levels[l]) == 0 {
			break
		}
	}
}

// rebuildFromLevel0 recomputes levels 1..topLevel and nonEmpty[1..] from level 0
// and numChunks (used on Open/recovery).
func (t *topTree) rebuildFromLevel0(numChunks uint64) {
	t.numChunks = numChunks
	if numChunks == 0 {
		for l := 0; l < 48; l++ {
			t.levels[l] = t.levels[l][:0]
			t.nonEmpty[l] = t.nonEmpty[l][:0]
		}
		return
	}
	for l := uint8(0); l < 47; l++ {
		parentLen := numChunks >> (l + 1)
		if parentLen == 0 {
			for k := l + 1; k < 48; k++ {
				t.levels[k] = t.levels[k][:0]
				t.nonEmpty[k] = t.nonEmpty[k][:0]
			}
			break
		}
		t.ensureLevelLen(l+1, parentLen)
		// Clear nonEmpty bits at level l+1 before populating.
		clear(t.nonEmpty[l+1])
		var hp []uint64
		for i := uint64(0); i < parentLen; i++ {
			lIdx := i << 1
			rIdx := lIdx | 1
			lLive := t.isLive(l, lIdx)
			rLive := t.isLive(l, rIdx)
			if lLive && rLive {
				hp = append(hp, i)
				t.setBit(l+1, i, true)
			} else if lLive {
				t.levels[l+1][i] = t.levels[l][lIdx]
				t.setBit(l+1, i, true)
			} else if rLive {
				t.levels[l+1][i] = t.levels[l][rIdx]
				t.setBit(l+1, i, true)
			} else {
				t.levels[l+1][i] = emptyHash
			}
		}
		if len(hp) > 0 {
			parentHashBatchLevels(t.levels[l], t.levels[l+1], hp)
		}
	}
}

// appendRoots appends all Tier-2 root hashes (rows >= 16, highest row first) to dst.
func (t *topTree) appendRoots(dst []utreexo.Hash) []utreexo.Hash {
	if t.numChunks == 0 {
		return dst
	}
	maxLevel := bits.Len64(t.numChunks) - 1
	for l := maxLevel; l >= 0; l-- {
		if (t.numChunks>>uint(l))&1 == 0 {
			continue
		}
		idx := (t.numChunks >> uint(l)) - 1
		if t.isLive(uint8(l), idx) {
			dst = append(dst, t.levels[l][idx])
		} else {
			dst = append(dst, emptyHash)
		}
	}
	return dst
}

// chunkLogicalPos returns the row-63 logical position of a live full chunk c (< t.numChunks).
func (t *topTree) chunkLogicalPos(c uint64, numLeaves uint64) (uint64, bool) {
	if c >= t.numChunks || !t.isLive(0, c) {
		return 0, false
	}
	topLevel := uint8(bits.Len64(c^t.numChunks) - 1)
	var relDepth uint8
	var relBits uint64
	cur := c
	for l := uint8(0); l < topLevel; l++ {
		if t.isLive(l, cur^1) {
			relBits |= (cur & 1) << relDepth
			relDepth++
		}
		cur >>= 1
	}
	rootPos := rootPosition63(numLeaves, chunkRows+topLevel)
	return (rootPos << relDepth) | relBits, true
}

// proveChunks computes the exact row-63 logical position for each chunk in
// sortedChunks (strictly ascending, all < t.numChunks and live) and appends all
// needed Tier-2 proof sibling fragments to outFrags.
// outChunkPos must have len >= len(sortedChunks); outChunkPos[i] corresponds to sortedChunks[i].
func (t *topTree) proveChunks(
	numLeaves uint64,
	sortedChunks []uint64,
	outChunkPos []uint64,
	outFrags *[]proofFragment,
) {
	if len(sortedChunks) == 0 || t.numChunks == 0 {
		return
	}

	type frame struct {
		level uint8
		idx   uint64
		pos   uint64
		lo    int
		hi    int
	}
	var stack [64]frame

	// Process each Tier-2 root from highest level down to 0, partitioning sortedChunks
	// monotonically from left to right.
	cursor := 0
	maxLevel := bits.Len64(t.numChunks) - 1
	for l := maxLevel; l >= 0 && cursor < len(sortedChunks); l-- {
		if (t.numChunks>>uint(l))&1 == 0 {
			continue
		}
		rootIdx := (t.numChunks >> uint(l)) - 1
		endChunk := (rootIdx + 1) << uint(l)

		// Find slice [cursor, end) of sortedChunks belonging to this root.
		var end int
		if sortedChunks[len(sortedChunks)-1] < endChunk {
			end = len(sortedChunks)
		} else {
			end = cursor + sort.Search(len(sortedChunks)-cursor, func(i int) bool {
				return sortedChunks[cursor+i] >= endChunk
			})
		}
		if end == cursor {
			continue
		}

		rootPos := rootPosition63(numLeaves, chunkRows+uint8(l))
		sp := 1
		stack[0] = frame{
			level: uint8(l),
			idx:   rootIdx,
			pos:   rootPos,
			lo:    cursor,
			hi:    end,
		}
		cursor = end

		for sp > 0 {
			sp--
			f := stack[sp]
			if f.level == 0 {
				outChunkPos[f.lo] = f.pos
				continue
			}

			childLevel := f.level - 1
			leftIdx := f.idx << 1
			rightIdx := leftIdx | 1
			leftLive := t.isLive(childLevel, leftIdx)
			rightLive := t.isLive(childLevel, rightIdx)

			if !leftLive {
				// Unary move-up from right child.
				stack[sp] = frame{level: childLevel, idx: rightIdx, pos: f.pos, lo: f.lo, hi: f.hi}
				sp++
				continue
			}
			if !rightLive {
				// Unary move-up from left child.
				stack[sp] = frame{level: childLevel, idx: leftIdx, pos: f.pos, lo: f.lo, hi: f.hi}
				sp++
				continue
			}

			// Partition sortedChunks[f.lo:f.hi] by midChunk = rightIdx << childLevel.
			midChunk := rightIdx << childLevel
			var mid int
			if sortedChunks[f.hi-1] < midChunk {
				mid = f.hi
			} else if sortedChunks[f.lo] >= midChunk {
				mid = f.lo
			} else {
				mid = f.lo + sort.Search(f.hi-f.lo, func(i int) bool {
					return sortedChunks[f.lo+i] >= midChunk
				})
			}

			leftDel := mid > f.lo
			rightDel := f.hi > mid
			leftPos := f.pos << 1
			rightPos := leftPos | 1

			if leftDel && !rightDel {
				*outFrags = append(*outFrags, proofFragment{
					pos:  rightPos,
					hash: t.levels[childLevel][rightIdx],
				})
				stack[sp] = frame{level: childLevel, idx: leftIdx, pos: leftPos, lo: f.lo, hi: mid}
				sp++
			} else if !leftDel && rightDel {
				*outFrags = append(*outFrags, proofFragment{
					pos:  leftPos,
					hash: t.levels[childLevel][leftIdx],
				})
				stack[sp] = frame{level: childLevel, idx: rightIdx, pos: rightPos, lo: mid, hi: f.hi}
				sp++
			} else {
				// Both sides targeted (detwinned).
				stack[sp] = frame{level: childLevel, idx: rightIdx, pos: rightPos, lo: mid, hi: f.hi}
				sp++
				stack[sp] = frame{level: childLevel, idx: leftIdx, pos: leftPos, lo: f.lo, hi: mid}
				sp++
			}
		}
	}
}

// descendLogical descends from Tier-2 root (startLevel, startIdx) by up to
// remaining logical steps using the low `remaining` bits of pathBits (MSB first).
//
// If remaining reaches 0 inside Tier 2: (hash, 0, 0, true).
// If level reaches 0 with remaining > 0: (emptyHash, chunkID, remaining, false).
func (t *topTree) descendLogical(
	startLevel uint8,
	startIdx uint64,
	remaining uint8,
	pathBits uint64,
) (hash utreexo.Hash, exitChunk uint64, remOut uint8, resolved bool) {
	if !t.isLive(startLevel, startIdx) {
		return emptyHash, 0, 0, true
	}

	level := startLevel
	idx := startIdx
	for remaining > 0 {
		if level == 0 {
			return emptyHash, idx, remaining, false
		}
		childLevel := level - 1
		leftIdx := idx << 1
		rightIdx := leftIdx | 1
		leftLive := t.isLive(childLevel, leftIdx)
		rightLive := t.isLive(childLevel, rightIdx)

		if !leftLive {
			level = childLevel
			idx = rightIdx
			continue
		}
		if !rightLive {
			level = childLevel
			idx = leftIdx
			continue
		}

		remaining--
		if (pathBits>>remaining)&1 == 0 {
			level = childLevel
			idx = leftIdx
		} else {
			level = childLevel
			idx = rightIdx
		}
	}

	return t.levels[level][idx], 0, 0, true
}
