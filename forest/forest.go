package forest

import (
	"fmt"
	"math/bits"
	"slices"
	"sort"
	"sync"
	"sync/atomic"

	"github.com/utreexo/utreexo"
)

// Compile-time assertion that *Forest satisfies utreexo.Utreexo.
var _ utreexo.Utreexo = (*Forest)(nil)

// compactTile holds a Tier-0 tile in live-leaves-only compact form.
// Empty tiles have mask.isEmpty() and len(hashes) == 0.
type compactTile struct {
	mask   mask256
	hashes []utreexo.Hash
}

// leafHash reads a single leaf's 32-byte hash in O(1) without rebuilding rows 1..7.
func (ct compactTile) leafHash(localIdx uint8) utreexo.Hash {
	if !ct.mask.has(localIdx) {
		return emptyHash
	}
	return ct.hashes[ct.mask.rank(localIdx)]
}

// Forest is a 3-tier subtree-tiled Utreexo accumulator implementing utreexo.Utreexo.
type Forest struct {
	mu sync.RWMutex

	dbpath string
	opts   options

	numLeaves uint64
	numBlocks uint64

	// Tier 2 (rows 16..topRow) and Tier 1 (rows 8..15).
	top topTree
	mid midTree

	// tailTile always holds the materialized Tier-0 subtree for tileID == numLeaves >> 8.
	// When numLeaves & 255 == 0, tailTile is empty and ready for the next leaf.
	tailTile subtree256

	// Compact live tile store for full tiles (tileID < numLeaves >> 8).
	tiles *tileStore

	// Pillar 1: 256-sharded Robin Hood live UTXO position index.
	posIdx *posIndex

	// Cumulative per-block add counts: len(blockPrefix) == numBlocks + 1,
	// blockPrefix[0] == 0, blockPrefix[numBlocks] == numLeaves.
	blockPrefix []uint64

	// Full-history segmented append-only undo log.
	undo *undoLog

	// Persistent fork-join worker pool for ApplyBatch and crash recovery rebuilds.
	pool *workerPool

	// Committed persistence metadata (updated on Flush/Close/Open).
	committedGen  uint64
	committedHash [32]byte

	// Lock-free mirror of tiles.dirtyBytes + undo.pendingBytes updated under
	// f.mu.Lock() so FlushNeeded() never blocks on f.mu.RLock() during ApplyBatch.
	flushPendingBytes atomic.Int64
	flushThreshold    int64

	// Test-only crash injection hook called at Flush step boundaries (nil in production).
	faultHook func(stage string) error

	// Scratch subtree256 used under write lock for single-block Modify/Undo helpers.
	scratchTile subtree256

	// Reusable ApplyBatch scratch storage (exclusively owned under f.mu.Lock()).
	stage1Live  [posShardCount]map[utreexo.Hash]uint64
	stage1Dead  [posShardCount]map[utreexo.Hash]struct{}
	stage2Tiles []subtree256
	stage4Frags [][]proofFragment
	stage4Order [][]fragOrder

	// Bulk super-window session state.
	bulkWinSeq   atomic.Uint64
	bulkPosOwner *BulkSession
}

// Position packing constants: 44-bit leafPos | 19-bit addIndex | 1-bit overflow flag.
const (
	posBits         = 44
	posMask         = (uint64(1) << posBits) - 1
	addIndexBits    = 19
	maxAddIndex     = (1 << addIndexBits) - 1 // 524,287 adds/block
	addIndexMask    = (uint64(1) << addIndexBits) - 1
	overflowFlagBit = uint64(1) << 63
)

func packPosAddIndex(leafPos uint64, addIndex int32) uint64 {
	return (uint64(uint32(addIndex))&addIndexMask)<<posBits | (leafPos & posMask)
}

func unpackLeafPos(packed uint64) uint64 {
	return packed & posMask
}

func unpackAddIndex(packed uint64) int32 {
	return int32((packed >> posBits) & addIndexMask)
}

// NewMemory creates an in-memory Forest with the given options.
func NewMemory(opts ...Option) (*Forest, error) {
	cfg := defaultOptions()
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}
	cfg.normalize()

	tileBudget, midBudget := splitCacheBudgets(cfg.maxCacheMemory)
	f := &Forest{
		opts:        cfg,
		tiles:       newTileStore("", tileBudget),
		posIdx:      newPosIndex(cfg.expectedLiveLeaves),
		blockPrefix: []uint64{0},
		undo:        newUndoLog("", cfg.undoDepth),
		pool:        newWorkerPool(cfg.workers),
	}
	f.mid.init("", midBudget, &f.top)
	return f, nil
}

// GetNumLeaves returns the total number of leaves ever added to the forest.
func (f *Forest) GetNumLeaves() uint64 {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.numLeaves
}

// GetTreeRows returns TreeRows(numLeaves), matching utreexo.Forest/Pollard/MapPollard.
func (f *Forest) GetTreeRows() uint8 {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return utreexo.TreeRows(f.numLeaves)
}

// GetRoots returns the current root hashes of the accumulator ordered from highest
// row to lowest row (matching utreexo.RootPositions).
func (f *Forest) GetRoots() []utreexo.Hash {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.getRootsLocked()
}

func (f *Forest) getRootsLocked() []utreexo.Hash {
	if f.numLeaves == 0 {
		return []utreexo.Hash{}
	}
	roots := make([]utreexo.Hash, 0, bits.OnesCount64(f.numLeaves))

	// Tier 2 roots: rows >= 16.
	roots = f.top.appendRoots(roots)

	// Tier 1 partial tail chunk roots: rows 8..15.
	tailTiles := (f.numLeaves >> tileRows) & (tileLeaves - 1)
	if tailTiles != 0 {
		ch := f.mid.getTailChunk(f.numLeaves >> chunkRows)
		for r := int(tileRows) - 1; r >= 0; r-- {
			if (tailTiles>>uint(r))&1 == 0 {
				continue
			}
			if ch == nil {
				roots = append(roots, emptyHash)
				continue
			}
			idx := uint16((tailTiles >> uint(r)) &^ 1)
			roots = append(roots, ch.nodeHash(uint8(r), idx))
		}
	}

	// Tier 0 partial tail tile roots: rows 0..7.
	tailLeaves := f.numLeaves & (tileLeaves - 1)
	if tailLeaves != 0 {
		for r := int(tileRows) - 1; r >= 0; r-- {
			if (tailLeaves>>uint(r))&1 == 0 {
				continue
			}
			idx := uint16((tailLeaves >> uint(r)) &^ 1)
			roots = append(roots, f.tailTile.nodeHash(uint8(r), idx))
		}
	}

	return roots
}

// readLeafHashLocked reads the exact 32-byte leaf hash at leafPos in O(1)
// without materializing internal rows 1..7.
func (f *Forest) readLeafHashLocked(leafPos uint64) (utreexo.Hash, error) {
	if leafPos >= f.numLeaves {
		return emptyHash, nil
	}
	tileID := leafPos >> tileRows
	localLeaf := uint8(leafPos & (tileLeaves - 1))
	if tileID == f.numLeaves>>tileRows {
		return f.tailTile.leafHash(localLeaf), nil
	}
	return f.tiles.readLeafHash(tileID, localLeaf, &f.mid)
}

// loadFullTileLocked loads a full tile (tileID < numLeaves>>8) into dst.
func (f *Forest) loadFullTileLocked(tileID uint64, dst *subtree256) error {
	ct, ok, err := f.tiles.get(tileID, &f.mid)
	if err != nil {
		return err
	}
	if !ok || ct.mask.isEmpty() {
		dst.reset()
		return nil
	}
	dst.loadCompact(ct.mask, ct.hashes)
	return nil
}

// saveFullTileLocked stores the compact live state of full tile tileID, updates Tier 1
// and Tier 2, and frees empty tiles/chunks.
func (f *Forest) saveFullTileLocked(tileID uint64, tile *subtree256) error {
	var buf [tileLeaves]utreexo.Hash
	mask, live := tile.exportCompact(buf[:0])
	tileRoot := tile.root()
	f.tiles.put(tileID, mask, live, tileRoot)

	chunkRoot, err := f.mid.setTileRoot(tileID, tileRoot)
	if err != nil {
		return err
	}
	chunkID := tileID >> tileRows
	if chunkID < f.top.numChunks {
		f.top.updateChunk(chunkID, chunkRoot)
	}
	return nil
}

// leafLogicalPosLocked computes the exact row-63 logical position of a live leaf at leafPos,
// optionally verifying that the stored 32-byte leaf hash equals expectedHash when verifyHash is true.
func (f *Forest) leafLogicalPosLocked(
	leafPos uint64,
	expectedHash utreexo.Hash,
	verifyHash bool,
	tileBuf *subtree256,
) (uint64, bool) {
	if leafPos >= f.numLeaves {
		return 0, false
	}

	rootRow := uint8(bits.Len64(leafPos^f.numLeaves) - 1)
	tileID := leafPos >> tileRows
	localLeaf := uint8(leafPos & (tileLeaves - 1))

	// Case 1: leaf belongs to a partial tail tile root (rootRow < 8).
	if rootRow < tileRows {
		if verifyHash && f.tailTile.leafHash(localLeaf) != expectedHash {
			return 0, false
		}
		relDepth, relBits, ok := f.tailTile.leafPath(localLeaf, rootRow)
		if !ok {
			return 0, false
		}
		anchor := rootPosition63(f.numLeaves, rootRow)
		return (anchor << relDepth) | uint64(relBits), true
	}

	// Fast path for committed full 1-leaf inline tiles: 0 disk I/O, d0=0, b0=0!
	var d0, b0 uint8
	if inlineLocal, isInline := f.tiles.isInlineOneLeaf(tileID); isInline {
		if inlineLocal != localLeaf {
			return 0, false
		}
		h, err := f.mid.tileRoot(tileID)
		if err != nil || h == emptyHash || (verifyHash && h != expectedHash) {
			return 0, false
		}
		d0, b0 = 0, 0
	} else {
		// Full tile: load and verify 32-byte hash in L1 cache (zero extra I/O).
		if err := f.loadFullTileLocked(tileID, tileBuf); err != nil {
			return 0, false
		}
		if verifyHash && tileBuf.leafHash(localLeaf) != expectedHash {
			return 0, false
		}
		var ok bool
		d0, b0, ok = tileBuf.leafPath(localLeaf, tileRows)
		if !ok {
			return 0, false
		}
	}

	chunkID := tileID >> tileRows
	localTile := uint8(tileID & (tileLeaves - 1))

	// Fast path for committed 1-live-tile inline Tier-1 chunks: 0 disk I/O, d1=0, b1=0!
	if rootRow >= chunkRows {
		if inlineLocalTile, _, isInlineChunk := f.mid.isInlineOneTile(chunkID); isInlineChunk {
			if inlineLocalTile != localTile {
				return 0, false
			}
			chunkPos, ok := f.top.chunkLogicalPos(chunkID, f.numLeaves)
			if !ok {
				return 0, false
			}
			return (chunkPos << d0) | uint64(b0), true
		}
	}

	ch, err := f.mid.getChunk(chunkID)
	if err != nil || ch == nil {
		return 0, false
	}

	// Case 2: leaf belongs to a partial tail chunk root (8 <= rootRow < 16).
	if rootRow < chunkRows {
		d1, b1, ok := ch.leafPath(localTile, rootRow-tileRows)
		if !ok {
			return 0, false
		}
		anchor := rootPosition63(f.numLeaves, rootRow)
		tilePos := (anchor << d1) | uint64(b1)
		return (tilePos << d0) | uint64(b0), true
	}

	// Case 3: leaf belongs to a Tier-2 root (rootRow >= 16).
	d1, b1, ok := ch.leafPath(localTile, tileRows)
	if !ok {
		return 0, false
	}
	chunkPos, ok := f.top.chunkLogicalPos(chunkID, f.numLeaves)
	if !ok {
		return 0, false
	}
	tilePos := (chunkPos << d1) | uint64(b1)
	return (tilePos << d0) | uint64(b0), true
}

// GetLeafPosition returns the row-63 logical position of a live leaf hash.
// Verifies the full 32-byte hash in-tile to guarantee zero 72-bit false positives.
func (f *Forest) GetLeafPosition(hash utreexo.Hash) (uint64, bool) {
	if hash == emptyHash {
		return 0, false
	}
	f.mu.RLock()
	defer f.mu.RUnlock()

	packed, needsVerify, ok := f.posIdx.Get(hash)
	if !ok {
		return 0, false
	}
	var tileBuf subtree256
	return f.leafLogicalPosLocked(unpackLeafPos(packed), hash, needsVerify, &tileBuf)
}

// GetHash returns the hash at the given row-63 logical position.
// Any out-of-range or adversarial position safely returns emptyHash without panicking.
func (f *Forest) GetHash(position uint64) utreexo.Hash {
	f.mu.RLock()
	defer f.mu.RUnlock()

	if f.numLeaves == 0 {
		return emptyHash
	}

	row := utreexo.DetectRow(position, DefaultForestRows)
	if row >= 64 {
		return emptyHash
	}
	maxRootRow := uint8(bits.Len64(f.numLeaves) - 1)
	if row > maxRootRow {
		return emptyHash
	}

	offset := position - startPositionAtRow63(row)
	validCount := f.numLeaves >> row
	if offset >= validCount {
		return emptyHash
	}

	branchLen := uint8(bits.Len64(offset^validCount) - 1)
	rootRow := row + branchLen
	var pathBits uint64
	if branchLen > 0 {
		pathBits = offset & ((uint64(1) << branchLen) - 1)
	}

	// Case 1: root is in Tier 0 partial tail tile (rootRow < 8).
	if rootRow < tileRows {
		tailLeaves := f.numLeaves & (tileLeaves - 1)
		startIdx := uint16((tailLeaves >> rootRow) &^ 1)
		h, _, _, resolved := f.tailTile.descendLogical(rootRow, startIdx, branchLen, pathBits)
		if !resolved {
			return emptyHash
		}
		return h
	}

	var chunkID uint64
	var chunkStartRow uint8
	var chunkStartIdx uint16
	remaining := branchLen

	if rootRow >= chunkRows {
		// Case 3: root is in Tier 2.
		startLevel := rootRow - chunkRows
		startIdx := (f.top.numChunks >> startLevel) - 1
		h, exitChunk, rem, resolved := f.top.descendLogical(startLevel, startIdx, remaining, pathBits)
		if resolved {
			return h
		}
		chunkID = exitChunk
		chunkStartRow = tileRows
		chunkStartIdx = 0
		remaining = rem
	} else {
		// Case 2: root is in Tier 1 partial tail chunk (8 <= rootRow < 16).
		chunkID = f.numLeaves >> chunkRows
		chunkStartRow = rootRow - tileRows
		tailTiles := (f.numLeaves >> tileRows) & (tileLeaves - 1)
		chunkStartIdx = uint16((tailTiles >> chunkStartRow) &^ 1)
	}

	// Descend through Tier 1 chunk.
	var exitTile uint8
	var rem uint8
	if chunkStartRow == tileRows && chunkStartIdx == 0 {
		if inlineLocalTile, _, isInlineChunk := f.mid.isInlineOneTile(chunkID); isInlineChunk {
			// 1-live-tile inline chunk: 0 internal logical branches, 0 disk I/O!
			exitTile = inlineLocalTile
			rem = remaining
			goto tier0Descend
		}
	}
	{
		ch, err := f.mid.getChunk(chunkID)
		if err != nil || ch == nil {
			return emptyHash
		}
		var h utreexo.Hash
		var resolved bool
		h, exitTile, rem, resolved = ch.descendLogical(chunkStartRow, chunkStartIdx, remaining, pathBits)
		if resolved {
			return h
		}
	}

tier0Descend:
	// Descend through Tier 0 full tile.
	tileID := (chunkID << tileRows) | uint64(exitTile)
	// Fast path: a full 1-leaf inline tile has 0 internal logical branches, so
	// any remaining > 0 immediately returns emptyHash with 0 disk I/O!
	if _, isInline := f.tiles.isInlineOneLeaf(tileID); isInline {
		return emptyHash
	}
	var tileBuf subtree256
	if err := f.loadFullTileLocked(tileID, &tileBuf); err != nil {
		return emptyHash
	}
	h, _, _, resolved := tileBuf.descendLogical(tileRows, 0, rem, pathBits)
	if !resolved {
		return emptyHash
	}
	return h
}

// Verify cryptographically verifies delHashes and proof against the forest's current
// roots and leaf count using utreexo.Verify.
func (f *Forest) Verify(delHashes []utreexo.Hash, proof utreexo.Proof, _ bool) error {
	f.mu.RLock()
	stump := utreexo.Stump{
		Roots:     f.getRootsLocked(),
		NumLeaves: f.numLeaves,
	}
	f.mu.RUnlock()

	_, err := utreexo.Verify(stump, delHashes, proof)
	return err
}

// Prove generates a canonical BIP-0181 inclusion proof for delHashes.
// Proof.Targets preserves the caller's delHashes order (in row-63 coordinates),
// and Proof.Proof is sorted in strictly ascending row-63 logical position order.
func (f *Forest) Prove(delHashes []utreexo.Hash) (utreexo.Proof, error) {
	f.mu.RLock()
	defer f.mu.RUnlock()

	if len(delHashes) == 0 {
		return utreexo.Proof{}, nil
	}
	if f.numLeaves == 0 {
		return utreexo.Proof{}, fmt.Errorf("cannot prove %d hashes in empty forest", len(delHashes))
	}

	type targetRef struct {
		callerIdx   int
		leafPos     uint64
		tileID      uint64
		localLeaf   uint8
		needsVerify bool
	}

	refs := make([]targetRef, len(delHashes))
	for i, h := range delHashes {
		if h == emptyHash {
			return utreexo.Proof{}, fmt.Errorf("cannot prove empty hash at index %d", i)
		}
		packed, needsVerify, ok := f.posIdx.Get(h)
		if !ok {
			return utreexo.Proof{}, fmt.Errorf("hash %x not found in forest", h[:8])
		}
		lp := unpackLeafPos(packed)
		refs[i] = targetRef{
			callerIdx:   i,
			leafPos:     lp,
			tileID:      lp >> tileRows,
			localLeaf:   uint8(lp & (tileLeaves - 1)),
			needsVerify: needsVerify,
		}
	}

	// Sort refs by leafPos to group by tile and chunk cleanly.
	sort.Slice(refs, func(i, j int) bool {
		return refs[i].leafPos < refs[j].leafPos
	})

	targets := make([]uint64, len(delHashes))
	frags := make([]proofFragment, 0, len(delHashes)*8)

	numFullTiles := f.numLeaves >> tileRows
	numFullChunks := f.numLeaves >> chunkRows

	type tileProofOut struct {
		tileID     uint64
		refLo      int
		refHi      int
		localTargs []localTarget
		localFrags []localProofFrag
	}

	tileOuts := make([]tileProofOut, 0, len(refs))
	var tileBuf subtree256

	for i := 0; i < len(refs); {
		tid := refs[i].tileID
		j := i + 1
		for j < len(refs) && refs[j].tileID == tid {
			j++
		}

		var delMask mask256
		if tid == numFullTiles {
			// Verify full 32-byte hashes directly in tailTile (zero extra I/O).
			for k := i; k < j; k++ {
				if refs[k].needsVerify && f.tailTile.leafHash(refs[k].localLeaf) != delHashes[refs[k].callerIdx] {
					return utreexo.Proof{}, fmt.Errorf("hash %x not found in forest", delHashes[refs[k].callerIdx][:8])
				}
				delMask.set(refs[k].localLeaf)
			}

			// Partial tail tile: prove each affected tail root (rows 0..7) directly.
			tailLeaves := f.numLeaves & (tileLeaves - 1)
			var localPos [tileLeaves]uint64
			for r := int(tileRows) - 1; r >= 0; r-- {
				if (tailLeaves>>uint(r))&1 == 0 {
					continue
				}
				rootIdx := uint16((tailLeaves >> uint(r)) &^ 1)
				anchor := rootPosition63(f.numLeaves, uint8(r))
				var lt []localTarget
				var lf []localProofFrag
				f.tailTile.proveSubtree(uint8(r), rootIdx, delMask, &lt, &lf)
				for _, t := range lt {
					localPos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
				}
				for _, pf := range lf {
					frags = append(frags, proofFragment{
						pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
						hash: pf.hash,
					})
				}
			}
			for k := i; k < j; k++ {
				targets[refs[k].callerIdx] = localPos[refs[k].localLeaf]
			}
		} else {
			// Full tile: load once, verify full 32-byte hashes in L1 cache, prove up to row 8.
			if err := f.loadFullTileLocked(tid, &tileBuf); err != nil {
				return utreexo.Proof{}, fmt.Errorf("load tile %d: %w", tid, err)
			}
			for k := i; k < j; k++ {
				if refs[k].needsVerify && tileBuf.leafHash(refs[k].localLeaf) != delHashes[refs[k].callerIdx] {
					return utreexo.Proof{}, fmt.Errorf("hash %x not found in forest", delHashes[refs[k].callerIdx][:8])
				}
				delMask.set(refs[k].localLeaf)
			}

			var lt []localTarget
			var lf []localProofFrag
			tileBuf.proveSubtree(tileRows, 0, delMask, &lt, &lf)
			tileOuts = append(tileOuts, tileProofOut{
				tileID:     tid,
				refLo:      i,
				refHi:      j,
				localTargs: lt,
				localFrags: lf,
			})
		}

		i = j
	}

	if len(tileOuts) > 0 {
		type chunkProofOut struct {
			chunkID    uint64
			tileOutLo  int
			tileOutHi  int
			localTargs []localTarget
			localFrags []localProofFrag
		}

		chunkOuts := make([]chunkProofOut, 0, len(tileOuts))
		fullChunkIDs := make([]uint64, 0, len(tileOuts))
		tileLogicalPos := make([]uint64, len(tileOuts))

		for ti := 0; ti < len(tileOuts); {
			cid := tileOuts[ti].tileID >> tileRows
			tj := ti + 1
			for tj < len(tileOuts) && (tileOuts[tj].tileID>>tileRows) == cid {
				tj++
			}

			var delTileMask mask256
			for k := ti; k < tj; k++ {
				delTileMask.set(uint8(tileOuts[k].tileID & (tileLeaves - 1)))
			}

			if cid == numFullChunks {
				// Partial tail chunk: prove each affected mid root (rows 8..15) directly.
				ch, err := f.mid.getChunk(cid)
				if err != nil {
					return utreexo.Proof{}, err
				}
				tailTiles := (f.numLeaves >> tileRows) & (tileLeaves - 1)
				var localTilePos [tileLeaves]uint64
				for r := int(tileRows) - 1; r >= 0; r-- {
					if (tailTiles>>uint(r))&1 == 0 {
						continue
					}
					rootIdx := uint16((tailTiles >> uint(r)) &^ 1)
					anchor := rootPosition63(f.numLeaves, tileRows+uint8(r))
					var lt []localTarget
					var lf []localProofFrag
					ch.proveSubtree(uint8(r), rootIdx, delTileMask, &lt, &lf)
					for _, t := range lt {
						localTilePos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
					}
					for _, pf := range lf {
						frags = append(frags, proofFragment{
							pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
							hash: pf.hash,
						})
					}
				}
				for k := ti; k < tj; k++ {
					tileLogicalPos[k] = localTilePos[uint8(tileOuts[k].tileID&(tileLeaves-1))]
				}
			} else if inlineLocalTile, _, isInlineChunk := f.mid.isInlineOneTile(cid); isInlineChunk {
				// 1-live-tile inline completed chunk: 0 disk I/O, d1=0, b1=0, 0 siblings!
				chunkOuts = append(chunkOuts, chunkProofOut{
					chunkID:    cid,
					tileOutLo:  ti,
					tileOutHi:  tj,
					localTargs: []localTarget{{localIdx: inlineLocalTile, relDepth: 0, relBits: 0}},
				})
				fullChunkIDs = append(fullChunkIDs, cid)
			} else {
				ch, err := f.mid.getChunk(cid)
				if err != nil {
					return utreexo.Proof{}, err
				}
				var lt []localTarget
				var lf []localProofFrag
				ch.proveSubtree(tileRows, 0, delTileMask, &lt, &lf)
				chunkOuts = append(chunkOuts, chunkProofOut{
					chunkID:    cid,
					tileOutLo:  ti,
					tileOutHi:  tj,
					localTargs: lt,
					localFrags: lf,
				})
				fullChunkIDs = append(fullChunkIDs, cid)
			}

			ti = tj
		}

		// Tier 2: prove all touched full chunks.
		if len(fullChunkIDs) > 0 {
			chunkLogicalPos := make([]uint64, len(fullChunkIDs))
			f.top.proveChunks(f.numLeaves, fullChunkIDs, chunkLogicalPos, &frags)

			for ci, co := range chunkOuts {
				cPos := chunkLogicalPos[ci]
				var localTilePos [tileLeaves]uint64
				for _, t := range co.localTargs {
					localTilePos[t.localIdx] = (cPos << t.relDepth) | uint64(t.relBits)
				}
				for _, pf := range co.localFrags {
					frags = append(frags, proofFragment{
						pos:  (cPos << pf.relDepth) | uint64(pf.relBits),
						hash: pf.hash,
					})
				}
				for k := co.tileOutLo; k < co.tileOutHi; k++ {
					tileLogicalPos[k] = localTilePos[uint8(tileOuts[k].tileID&(tileLeaves-1))]
				}
			}
		}

		// Stitch Tier-0 targets & fragments using resolved tileLogicalPos.
		for ti, to := range tileOuts {
			tPos := tileLogicalPos[ti]
			var localPos [tileLeaves]uint64
			for _, t := range to.localTargs {
				localPos[t.localIdx] = (tPos << t.relDepth) | uint64(t.relBits)
			}
			for _, pf := range to.localFrags {
				frags = append(frags, proofFragment{
					pos:  (tPos << pf.relDepth) | uint64(pf.relBits),
					hash: pf.hash,
				})
			}
			for k := to.refLo; k < to.refHi; k++ {
				targets[refs[k].callerIdx] = localPos[refs[k].localLeaf]
			}
		}
	}

	// Canonical BIP-0181 proof ordering: sort proof hashes by ascending row-63 logical position.
	var proofHashes []utreexo.Hash
	if len(frags) > 0 {
		slices.SortFunc(frags, func(a, b proofFragment) int {
			if a.pos < b.pos {
				return -1
			}
			if a.pos > b.pos {
				return 1
			}
			return 0
		})
		proofHashes = make([]utreexo.Hash, len(frags))
		for i, pf := range frags {
			proofHashes[i] = pf.hash
		}
	}

	return utreexo.Proof{
		Targets: targets,
		Proof:   proofHashes,
	}, nil
}

// Modify deletes delHashes then adds adds to the forest atomically.
// The proof argument is ignored (matching legacy Forest; use Verify separately if needed).
func (f *Forest) Modify(adds []utreexo.Leaf, delHashes []utreexo.Hash, _ utreexo.Proof) error {
	_, err := f.ModifyAndReturnTTLs(adds, delHashes, utreexo.Proof{})
	return err
}

// ModifyAndReturnTTLs deletes delHashes then adds adds to the forest atomically,
// returning the addIndex (within its creation block) of each deleted leaf.
func (f *Forest) ModifyAndReturnTTLs(adds []utreexo.Leaf, delHashes []utreexo.Hash, _ utreexo.Proof) ([]int32, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.modifyLocked(adds, delHashes, true)
}

func computeFlushThreshold(maxCacheMemory int64) int64 {
	thresh := maxCacheMemory / 2
	if thresh < 1 {
		thresh = 1
	}
	if thresh > 512<<20 {
		thresh = 512 << 20
	}
	return thresh
}

// syncFlushPendingBytesLocked mirrors dirty tile + dirty midTree + pending undo
// bytes into the lock-free atomic read by FlushNeeded(). Caller must hold f.mu.Lock().
func (f *Forest) syncFlushPendingBytesLocked() {
	f.flushPendingBytes.Store(f.tiles.dirtyBytes + f.undo.pendingBytes + f.mid.dirtyBytes(f.numLeaves>>chunkRows))
}

// rebuildPosIndexFromStateLocked rebuilds f.posIdx from the currently committed
// tiles, tailTile, and blockPrefix. Used only to roll back posIdx on a
// bulk-window error/abort so Forest remains completely unchanged on failure.
func (f *Forest) rebuildPosIndexFromStateLocked() error {
	f.posIdx.Clear()
	numFullTiles := f.numLeaves >> tileRows
	insertCompactTile := func(tid uint64, ct compactTile) error {
		pos := 0
		for w := 0; w < 4; w++ {
			word := ct.mask[w]
			for word != 0 {
				b := bits.TrailingZeros64(word)
				local := uint8(w*64 + b)
				lp := (tid << tileRows) | uint64(local)
				addIdx, err := deriveAddIndex(f.blockPrefix, lp)
				if err != nil {
					return err
				}
				if err := f.posIdx.Insert(ct.hashes[pos], packPosAddIndex(lp, addIdx), f.readLeafHashLocked); err != nil {
					return err
				}
				pos++
				word &= word - 1
			}
		}
		return nil
	}
	if f.tiles.isMemoryOnly() {
		for tid, ct := range f.tiles.dirty {
			if tid >= numFullTiles || ct.mask.isEmpty() {
				continue
			}
			if err := insertCompactTile(tid, ct); err != nil {
				return err
			}
		}
	} else {
		for tid := uint64(0); tid < numFullTiles; tid++ {
			ct, ok, err := f.tiles.get(tid, &f.mid)
			if err != nil {
				return err
			}
			if !ok || ct.mask.isEmpty() {
				continue
			}
			if err := insertCompactTile(tid, ct); err != nil {
				return err
			}
		}
	}
	tailRem := f.numLeaves & (tileLeaves - 1)
	if tailRem != 0 && !f.tailTile.isEmpty() {
		base := numFullTiles << tileRows
		for w := 0; w < 4; w++ {
			word := f.tailTile.m0[w]
			for word != 0 {
				b := bits.TrailingZeros64(word)
				local := uint8(w*64 + b)
				lp := base | uint64(local)
				addIdx, err := deriveAddIndex(f.blockPrefix, lp)
				if err != nil {
					return err
				}
				if err := f.posIdx.Insert(f.tailTile.leafHash(local), packPosAddIndex(lp, addIdx), f.readLeafHashLocked); err != nil {
					return err
				}
				word &= word - 1
			}
		}
	}
	return nil
}

func (f *Forest) modifyLocked(adds []utreexo.Leaf, delHashes []utreexo.Hash, recordUndo bool) ([]int32, error) {
	defer f.syncFlushPendingBytesLocked()
	if len(adds) > maxAddIndex {
		return nil, fmt.Errorf("too many adds in single block: %d exceeds max %d", len(adds), maxAddIndex)
	}
	if f.numLeaves+uint64(len(adds)) > posMask {
		return nil, fmt.Errorf("numLeaves overflow: %d + %d exceeds 44-bit limit", f.numLeaves, len(adds))
	}

	numLeavesBefore := f.numLeaves

	// Phase A: Atomically validate and verify all deletions before mutating any state.
	var delPositions []uint64
	var addIndexes []int32
	if len(delHashes) > 0 {
		delPositions = make([]uint64, len(delHashes))
		addIndexes = make([]int32, len(delHashes))
		var seen map[uint64]struct{}
		if len(delHashes) > 1 {
			seen = make(map[uint64]struct{}, len(delHashes))
		}
		for i, h := range delHashes {
			if h == emptyHash {
				return nil, fmt.Errorf("cannot delete empty hash at index %d", i)
			}
			packed, ok, err := f.posIdx.GetVerified(h, f.readLeafHashLocked)
			if err != nil {
				return nil, err
			}
			if !ok {
				return nil, fmt.Errorf("delHash %x not found in forest", h[:8])
			}
			lp := unpackLeafPos(packed)
			if seen != nil {
				if _, dup := seen[lp]; dup {
					return nil, fmt.Errorf("duplicate delHash %x at index %d", h[:8], i)
				}
				seen[lp] = struct{}{}
			}
			delPositions[i] = lp
			addIndexes[i] = unpackAddIndex(packed)
		}
	}

	// Phase B: Apply deletions (evict from posIdx + coalesce per tile).
	if len(delHashes) > 0 {
		for i, h := range delHashes {
			f.posIdx.DeleteVerified(h, delPositions[i])
		}

		sortedDels := make([]uint64, len(delPositions))
		copy(sortedDels, delPositions)
		slices.Sort(sortedDels)

		numFullTiles := f.numLeaves >> tileRows
		for i := 0; i < len(sortedDels); {
			tid := sortedDels[i] >> tileRows
			var dirty mask256
			j := i
			for j < len(sortedDels) && (sortedDels[j]>>tileRows) == tid {
				dirty.set(uint8(sortedDels[j] & (tileLeaves - 1)))
				j++
			}

			if tid == numFullTiles {
				for k := i; k < j; k++ {
					f.tailTile.setLeaf(uint8(sortedDels[k]&(tileLeaves-1)), emptyHash)
				}
				f.tailTile.updateDirty(dirty)
			} else {
				if err := f.loadFullTileLocked(tid, &f.scratchTile); err != nil {
					return nil, fmt.Errorf("load tile %d: %w", tid, err)
				}
				for k := i; k < j; k++ {
					f.scratchTile.setLeaf(uint8(sortedDels[k]&(tileLeaves-1)), emptyHash)
				}
				f.scratchTile.updateDirty(dirty)
				if err := f.saveFullTileLocked(tid, &f.scratchTile); err != nil {
					return nil, fmt.Errorf("save tile %d: %w", tid, err)
				}
			}

			i = j
		}
	}

	// Phase C: Apply additions sequentially into tailTile, flushing completed tiles
	// to compact store / Tier 1 / Tier 2 as 256-leaf boundaries are crossed.
	if len(adds) > 0 {
		var dirty mask256
		for i, leaf := range adds {
			leafPos := f.numLeaves
			localLeaf := uint8(leafPos & (tileLeaves - 1))

			// Advance numLeaves after setting the leaf in tailTile so any collision
			// readback inside posIdx.Insert can read all previously inserted leaves.
			if leaf.Hash != emptyHash {
				f.tailTile.setLeaf(localLeaf, leaf.Hash)
				dirty.set(localLeaf)
				f.numLeaves++
				if err := f.posIdx.Insert(leaf.Hash, packPosAddIndex(leafPos, int32(i)), f.readLeafHashLocked); err != nil {
					return nil, err
				}
			} else {
				f.numLeaves++
			}

			if f.numLeaves&(tileLeaves-1) == 0 {
				if !dirty.isEmpty() {
					f.tailTile.updateDirty(dirty)
					dirty = mask256{}
				}
				completedTileID := (f.numLeaves >> tileRows) - 1
				var buf [tileLeaves]utreexo.Hash
				mask, live := f.tailTile.exportCompact(buf[:0])
				tileRoot := f.tailTile.root()
				f.tiles.put(completedTileID, mask, live, tileRoot)

				chunkRoot, err := f.mid.setTileRoot(completedTileID, tileRoot)
				if err != nil {
					return nil, fmt.Errorf("set tile root %d: %w", completedTileID, err)
				}

				if f.numLeaves&(chunkLeaves-1) == 0 {
					f.top.appendChunk(chunkRoot)
				}

				f.tailTile.reset()
			}
		}

		if !dirty.isEmpty() {
			f.tailTile.updateDirty(dirty)
		}
	}

	f.blockPrefix = append(f.blockPrefix, f.numLeaves)
	f.numBlocks++
	if recordUndo {
		f.undo.appendBlock(uint32(len(adds)), numLeavesBefore, delPositions, delHashes)
	}

	return addIndexes, nil
}

// Undo reverts the most recent block modification (Modify or ApplyBatch).
//
// Validation rules:
//   - len(prevAdds) must match the undone block's add count (elements of prevAdds
//     may be zeroed; actual added hashes are read from the tail tiles directly).
//   - len(delHashes) and delHashes order must match the recorded undo checksum.
//   - If len(prevRoots) > 0, the restored roots must match prevRoots exactly; on
//     mismatch, Undo rolls back cleanly and leaves the forest unchanged.
func (f *Forest) Undo(prevAdds []utreexo.Hash, _ utreexo.Proof, delHashes, prevRoots []utreexo.Hash) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	defer f.syncFlushPendingBytesLocked()

	if f.numBlocks == 0 {
		return fmt.Errorf("undo error: forest has no blocks to undo")
	}

	rec, err := f.undo.peekLast()
	if err != nil {
		return fmt.Errorf("undo error: %w", err)
	}
	if uint64(len(prevAdds)) != uint64(rec.numAdds) {
		return fmt.Errorf("undo error: prevAdds length %d does not match recorded numAdds %d",
			len(prevAdds), rec.numAdds)
	}
	if uint64(len(delHashes)) != uint64(rec.numDels) {
		return fmt.Errorf("undo error: delHashes length %d does not match recorded numDels %d",
			len(delHashes), rec.numDels)
	}
	if got := delOrderChecksum(delHashes); got != rec.delChecksum {
		return fmt.Errorf("undo error: delHashes order/content checksum mismatch (got %04x, want %04x)",
			got, rec.delChecksum)
	}

	numAdds := uint64(rec.numAdds)
	if numAdds > f.numLeaves {
		return fmt.Errorf("undo error: recorded numAdds %d exceeds numLeaves %d", numAdds, f.numLeaves)
	}
	newNumLeaves := f.numLeaves - numAdds
	if len(prevRoots) > 0 && len(prevRoots) != bits.OnesCount64(newNumLeaves) {
		return fmt.Errorf("undo error: prevRoots count %d does not match expected %d for numLeaves=%d",
			len(prevRoots), bits.OnesCount64(newNumLeaves), newNumLeaves)
	}

	// Decode and bounds-check all deleted leaf positions before mutating anything.
	delPositions := make([]uint64, len(delHashes))
	for i, h := range delHashes {
		if h == emptyHash {
			return fmt.Errorf("undo error: empty hash in delHashes at index %d", i)
		}
		delta := rec.delDeltas[i]
		if delta == 0 || delta > newNumLeaves {
			return fmt.Errorf("undo error: invalid del delta %d for newNumLeaves %d", delta, newNumLeaves)
		}
		delPositions[i] = newNumLeaves - delta
	}

	// Capture undone added leaves directly from tail/full tiles (both for posIdx eviction
	// and for clean rollback if prevRoots validation fails).
	oldNumLeaves := f.numLeaves
	var undoneAdds []utreexo.Leaf
	if numAdds > 0 {
		undoneAdds = make([]utreexo.Leaf, numAdds)
		for i := uint64(0); i < numAdds; i++ {
			lp := newNumLeaves + i
			h, err := f.readLeafHashLocked(lp)
			if err != nil {
				return fmt.Errorf("undo error: read added leaf at %d: %w", lp, err)
			}
			undoneAdds[i] = utreexo.Leaf{Hash: h}
		}
	}

	// Step A: Evict undone adds from posIdx and shrink tiles / Tier 1 / Tier 2.
	for i := uint64(0); i < numAdds; i++ {
		h := undoneAdds[i].Hash
		if h != emptyHash {
			f.posIdx.DeleteVerified(h, newNumLeaves+i)
		}
	}

	oldTailTileID := oldNumLeaves >> tileRows
	newTailTileID := newNumLeaves >> tileRows
	newTailRem := uint16(newNumLeaves & (tileLeaves - 1))

	if newTailTileID < oldTailTileID {
		// Crossed one or more 256-leaf tile boundaries backward.
		for tid := newTailTileID + 1; tid < oldTailTileID; tid++ {
			f.tiles.deleteTile(tid)
		}
		if err := f.mid.truncateToTiles(newTailTileID); err != nil {
			return fmt.Errorf("undo error: truncate midTree to %d: %w", newTailTileID, err)
		}
		f.top.truncate(newNumLeaves >> chunkRows)

		if newTailRem == 0 {
			f.tiles.deleteTile(newTailTileID)
			f.tailTile.reset()
		} else {
			if err := f.loadFullTileLocked(newTailTileID, &f.tailTile); err != nil {
				return fmt.Errorf("undo error: load tail tile %d: %w", newTailTileID, err)
			}
			f.tiles.deleteTile(newTailTileID)
			f.tailTile.m0.clearFrom(newTailRem)
			f.tailTile.rebuildAll()
		}
	} else if numAdds > 0 {
		// Stayed within the same partial tail tile.
		f.tailTile.m0.clearFrom(newTailRem)
		f.tailTile.rebuildAll()
	}

	f.numLeaves = newNumLeaves
	f.blockPrefix = f.blockPrefix[:len(f.blockPrefix)-1]
	f.numBlocks--

	// Step B: Resurrect deleted leaves at their original (leafPos, addIndex).
	if len(delHashes) > 0 {
		type resEntry struct {
			leafPos  uint64
			hash     utreexo.Hash
			addIndex int32
		}
		entries := make([]resEntry, len(delHashes))
		for i, lp := range delPositions {
			addIdx, err := deriveAddIndex(f.blockPrefix, lp)
			if err != nil {
				// Restore before returning error.
				_, _ = f.modifyLocked(undoneAdds, nil, false)
				return fmt.Errorf("undo error: %w", err)
			}
			entries[i] = resEntry{leafPos: lp, hash: delHashes[i], addIndex: addIdx}
		}
		sort.Slice(entries, func(i, j int) bool {
			return entries[i].leafPos < entries[j].leafPos
		})

		// First write resurrected leaves into tiles + upper tree, then insert into posIdx
		// so collision readbacks see every resurrected leaf already present in its tile.
		numFullTiles := f.numLeaves >> tileRows
		for i := 0; i < len(entries); {
			tid := entries[i].leafPos >> tileRows
			j := i
			var dirty mask256
			for j < len(entries) && (entries[j].leafPos>>tileRows) == tid {
				dirty.set(uint8(entries[j].leafPos & (tileLeaves - 1)))
				j++
			}

			if tid == numFullTiles {
				for k := i; k < j; k++ {
					f.tailTile.setLeaf(uint8(entries[k].leafPos&(tileLeaves-1)), entries[k].hash)
				}
				f.tailTile.updateDirty(dirty)
			} else {
				if err := f.loadFullTileLocked(tid, &f.scratchTile); err != nil {
					return fmt.Errorf("undo error: load tile %d: %w", tid, err)
				}
				for k := i; k < j; k++ {
					f.scratchTile.setLeaf(uint8(entries[k].leafPos&(tileLeaves-1)), entries[k].hash)
				}
				f.scratchTile.updateDirty(dirty)
				if err := f.saveFullTileLocked(tid, &f.scratchTile); err != nil {
					return fmt.Errorf("undo error: save tile %d: %w", tid, err)
				}
			}
			i = j
		}

		for _, e := range entries {
			if err := f.posIdx.Insert(e.hash, packPosAddIndex(e.leafPos, e.addIndex), f.readLeafHashLocked); err != nil {
				return fmt.Errorf("undo error: posIdx insert: %w", err)
			}
		}
	}

	// Step C: Verify prevRoots if supplied; roll back atomically on mismatch.
	if len(prevRoots) > 0 {
		gotRoots := f.getRootsLocked()
		if !slices.Equal(gotRoots, prevRoots) {
			// Roll back by re-applying the exact block without appending a duplicate undo record.
			_, _ = f.modifyLocked(undoneAdds, delHashes, false)
			return fmt.Errorf("undo error: restored roots do not match prevRoots")
		}
	}

	// Step D: Commit undo pop.
	f.undo.popLast()
	return nil
}

// String returns a human-readable representation of the forest using utreexo.String.
func (f *Forest) String() string {
	return utreexo.String(f)
}
