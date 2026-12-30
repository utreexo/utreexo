package forest

import (
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"sync"
	"sync/atomic"

	"github.com/utreexo/utreexo"
)

// BulkOptions controls the super-window 3-pass bulk execution engine.
type BulkOptions struct {
	// ScratchDir is the directory for temporary stripe/fragment/undo scratch
	// files. When empty, defaults to <dbpath>/bulk_tmp/win_<seq> (or an OS temp
	// dir in NewMemory mode) and is removed on Close/Abort.
	ScratchDir string

	// GenerateProofs produces canonical BIP-0181 proofs and per-block Roots for
	// every block in the window (archival bridge catch-up).
	GenerateProofs bool

	// GenerateRoots produces per-block Roots without generating proofs (pruned
	// bridge catch-up). Ignored (implicitly true) when GenerateProofs == true.
	// When both GenerateProofs and GenerateRoots are false, Pass 2 runs in
	// fast-forward mode (single rebuildAll per tile at window end).
	GenerateRoots bool

	// NumStripes targets the number of chunk-aligned tile-stripe event files
	// (default 32, clamped to [1..64]).
	NumStripes int

	// BlockBucketSize is the number of blocks per Pass-2 -> Pass-3 fragment
	// bucket and Ascending-Chunk Watermark streaming step (default 4096).
	BlockBucketSize int

	// ExpectedNewLeaves is an optional hint for sizing growth stripes (default 0
	// uses ~64M leaves).
	ExpectedNewLeaves uint64
}

func (o *BulkOptions) normalize() {
	if o.NumStripes <= 0 {
		o.NumStripes = 32
	}
	if o.BlockBucketSize <= 0 {
		o.BlockBucketSize = 4096
	}
	if o.BlockBucketSize > 65535 {
		o.BlockBucketSize = 65535
	}
	if o.GenerateProofs {
		o.GenerateRoots = true
	}
}

type bulkWindowState uint8

const (
	bulkStateSealed bulkWindowState = iota
	bulkStateExecuting
	bulkStateCommitted
	bulkStateAborted
)

type bulkStripeLocalBuf struct {
	buf    []byte
	events int
	adds   int
	delSum delSum256
}

type bulkStripeWorkerScratch struct {
	stripes []bulkStripeLocalBuf
}

// pass3WorkerPool recycles per-worker Pass-3 proof assembly scratch buffers
// across 512-block buckets (eliminating ~9.5 GB of repeated frags/order allocs).
type pass3AssemblyScratch struct {
	frags []proofFragment
	order []fragOrder
}

var pass3ScratchPool = sync.Pool{
	New: func() any {
		return &pass3AssemblyScratch{}
	},
}

func isZeroHash(h utreexo.Hash) bool {
	return (binary.LittleEndian.Uint64(h[0:8]) |
		binary.LittleEndian.Uint64(h[8:16]) |
		binary.LittleEndian.Uint64(h[16:24]) |
		binary.LittleEndian.Uint64(h[24:32])) == 0
}

// BulkSession owns Pass 1 of a super-window: parallel 256-sharded posIdx
// resolution/updates, parallel undo record encoding, and chunk-aligned
// tile-stripe event scatter.
type BulkSession struct {
	f          *Forest
	prev       *BulkWindow // non-nil when started via BeginNextBulkWindow
	opts       BulkOptions
	scratchDir string
	ownsDir    bool

	baseNumLeaves uint64
	baseNumBlocks uint64
	numLeavesAt   []uint64 // len == numBlocks + 1; numLeavesAt[0] == baseNumLeaves
	delCounts     []uint32 // per-block len(DelHashes)

	stripes   *stripeWriterPool
	undoSpill *undoSpillBuf

	// Dedicated Pass-1 worker pool (independent of f.pool so Pass 1(W+1) never
	// contends with Window W's Pass 2) and reusable scratch slices.
	p1Pool        *workerPool
	shardOpsBuf   []shardOp
	delLeafPosBuf []uint64
	delAddIdxBuf  []int32
	stripeWorkers []bulkStripeWorkerScratch

	sealed  bool
	aborted bool
}

// BeginBulkWindow starts Pass 1 of a super-window from f's current state.
func (f *Forest) BeginBulkWindow(opts BulkOptions) (*BulkSession, error) {
	f.mu.Lock()
	if f.bulkPosOwner != nil {
		f.mu.Unlock()
		return nil, fmt.Errorf("forest already has an active BulkSession")
	}
	baseNumLeaves := f.numLeaves
	baseNumBlocks := f.numBlocks
	sess, err := f.newBulkSessionLocked(nil, baseNumLeaves, baseNumBlocks, opts)
	if err != nil {
		f.mu.Unlock()
		return nil, err
	}
	f.bulkPosOwner = sess
	f.mu.Unlock()
	return sess, nil
}

// BeginNextBulkWindow starts Window W+1's Pass 1 immediately after prev
// (Window W) has called SealPass1(), inheriting prev's post-Pass-1 posIdx and
// FinalNumLeaves while prev.Execute runs Pass 2+3 concurrently!
func (f *Forest) BeginNextBulkWindow(prev *BulkWindow, opts BulkOptions) (*BulkSession, error) {
	if prev == nil {
		return f.BeginBulkWindow(opts)
	}
	f.mu.Lock()
	if f.bulkPosOwner != nil {
		f.mu.Unlock()
		return nil, fmt.Errorf("forest already has an active BulkSession")
	}
	prev.stateMu.RLock()
	st := prev.state
	prev.stateMu.RUnlock()
	if st == bulkStateAborted {
		f.mu.Unlock()
		return nil, fmt.Errorf("cannot begin next bulk window after aborted window")
	}

	baseNumLeaves := prev.finalNumLeaves
	baseNumBlocks := prev.baseNumBlocks + uint64(prev.numBlocks)
	sess, err := f.newBulkSessionLocked(prev, baseNumLeaves, baseNumBlocks, opts)
	if err != nil {
		f.mu.Unlock()
		return nil, err
	}
	f.bulkPosOwner = sess
	f.mu.Unlock()
	return sess, nil
}

func (f *Forest) newBulkSessionLocked(prev *BulkWindow, baseNumLeaves, baseNumBlocks uint64,
	opts BulkOptions) (*BulkSession, error) {

	opts.normalize()
	scratchDir := opts.ScratchDir
	ownsDir := true
	if scratchDir == "" {
		if f.dbpath != "" {
			scratchDir = filepath.Join(f.dbpath, "bulk_tmp",
				fmt.Sprintf("win_%d", f.bulkWinSeq.Add(1)))
		} else {
			tmp, err := os.MkdirTemp("", "forest-bulk-*")
			if err != nil {
				return nil, err
			}
			scratchDir = tmp
		}
	}
	if err := os.MkdirAll(scratchDir, 0o700); err != nil {
		return nil, err
	}

	layout := makeStripeLayout(baseNumLeaves, opts.NumStripes, opts.ExpectedNewLeaves)
	workers := f.opts.workers
	if workers < 1 {
		workers = 1
	}
	return &BulkSession{
		f:             f,
		prev:          prev,
		opts:          opts,
		scratchDir:    scratchDir,
		ownsDir:       ownsDir,
		baseNumLeaves: baseNumLeaves,
		baseNumBlocks: baseNumBlocks,
		numLeavesAt:   []uint64{baseNumLeaves},
		stripes:       newStripeWriterPool(scratchDir, layout),
		undoSpill:     newUndoSpillBuf(scratchDir),
		p1Pool:        newWorkerPool(workers),
	}, nil
}

// collisionReadLeaf resolves the exact 32-byte hash at leafPos when a rare
// 72-bit posIdx tag collision occurs during Pass 1.
func (s *BulkSession) collisionReadLeaf(leafPos uint64) (utreexo.Hash, error) {
	// Case 1: leaf was added earlier inside THIS Pass-1 session.
	if leafPos >= s.baseNumLeaves {
		h, ok, err := s.stripes.lookupAddedLeaf(leafPos)
		if err != nil {
			return emptyHash, err
		}
		if !ok {
			return emptyHash, nil
		}
		return h, nil
	}

	// Case 2: leaf belongs to an overlapped previous window that may still be
	// running Pass 2+3 before committing into f.tiles.
	if s.prev != nil && leafPos >= s.prev.baseNumLeaves {
		return s.prev.readLeafForNextWindow(leafPos)
	}

	// Case 3: leaf is already committed in f.tiles / f.tailTile.
	s.f.mu.RLock()
	h, err := s.f.readLeafHashLocked(leafPos)
	s.f.mu.RUnlock()
	return h, err
}

// IngestBatch processes a contiguous batch of blocks through Pass 1 (256-sharded
// posIdx lookup/update, parallel undo encoding, and tile-stripe event scatter).
// Returns per-block creation-block addIndexes for each DelHash immediately so
// callers can record TTL spends during Pass 1.
func (s *BulkSession) IngestBatch(blocks []BlockInput) ([][]int32, error) {
	if s.sealed || s.aborted {
		return nil, fmt.Errorf("BulkSession already sealed or aborted")
	}
	B := len(blocks)
	if B == 0 {
		return nil, nil
	}

	baseRelBlk := len(s.numLeavesAt) - 1
	if uint64(baseRelBlk+B) >= uint64(wireBlkMask) {
		return nil, fmt.Errorf("BulkSession block count overflow")
	}

	batchNumLeavesAt := make([]uint64, B+1)
	batchDelOffsets := make([]uint32, B+1)
	batchNumLeavesAt[0] = s.numLeavesAt[baseRelBlk]
	var totalDels uint64

	for b := 0; b < B; b++ {
		nAdds := len(blocks[b].Adds)
		if nAdds > maxAddIndex {
			return nil, fmt.Errorf("block %d: %d adds exceeds max %d", baseRelBlk+b, nAdds, maxAddIndex)
		}
		batchNumLeavesAt[b+1] = batchNumLeavesAt[b] + uint64(nAdds)
		batchDelOffsets[b+1] = batchDelOffsets[b] + uint32(len(blocks[b].DelHashes))
		totalDels += uint64(len(blocks[b].DelHashes))
	}
	if batchNumLeavesAt[B] > posMask {
		return nil, fmt.Errorf("numLeaves overflow: %d exceeds 44-bit limit", batchNumLeavesAt[B])
	}

	workers := s.f.opts.workers
	if workers < 1 {
		workers = 1
	}

	// Parallel shard counting across P contiguous block partitions so exact
	// ascending block order (and DEL-before-ADD order) is preserved in every shard.
	pParts := workers
	if pParts > 24 {
		pParts = 24
	}
	if pParts > B {
		pParts = B
	}
	if B < 32 {
		pParts = 1
	}

	partCounts := make([][posShardCount]int, pParts)
	var countErr atomic.Value
	s.p1Pool.parallelFor(pParts, 1, func(_ int, p int) {
		bLo := p * B / pParts
		bHi := (p + 1) * B / pParts
		lc := &partCounts[p]
		for b := bLo; b < bHi; b++ {
			for j, h := range blocks[b].DelHashes {
				if isZeroHash(h) {
					countErr.CompareAndSwap(nil, fmt.Errorf("block %d: empty delHash at index %d", baseRelBlk+b, j))
					return
				}
				lc[h[0]]++
			}
			for _, leaf := range blocks[b].Adds {
				if !isZeroHash(leaf.Hash) {
					lc[leaf.Hash[0]]++
				}
			}
		}
	})
	if v := countErr.Load(); v != nil {
		return nil, v.(error)
	}

	// Prefix-sum partition counts into per-shard and per-partition offsets.
	totalShardOps := 0
	var shardStarts [posShardCount + 1]int
	partCursors := make([][posShardCount]int, pParts)
	for shIdx := 0; shIdx < posShardCount; shIdx++ {
		shardStarts[shIdx] = totalShardOps
		for p := 0; p < pParts; p++ {
			partCursors[p][shIdx] = totalShardOps
			totalShardOps += partCounts[p][shIdx]
		}
	}
	shardStarts[posShardCount] = totalShardOps

	if cap(s.shardOpsBuf) < totalShardOps {
		s.shardOpsBuf = make([]shardOp, totalShardOps)
	}
	allShardOps := s.shardOpsBuf[:totalShardOps]

	// Parallel scatter into flat shard op array (DELs before ADDs for every block).
	s.p1Pool.parallelFor(pParts, 1, func(_ int, p int) {
		bLo := p * B / pParts
		bHi := (p + 1) * B / pParts
		cur := &partCursors[p]
		for b := bLo; b < bHi; b++ {
			delBase := batchDelOffsets[b]
			for j, h := range blocks[b].DelHashes {
				shIdx := h[0]
				pos := cur[shIdx]
				allShardOps[pos] = shardOp{
					hash:    h,
					opIndex: delBase + uint32(j),
					isAdd:   false,
				}
				cur[shIdx] = pos + 1
			}
			addBase := batchNumLeavesAt[b]
			for i, leaf := range blocks[b].Adds {
				if isZeroHash(leaf.Hash) {
					continue
				}
				shIdx := leaf.Hash[0]
				pos := cur[shIdx]
				allShardOps[pos] = shardOp{
					hash:    leaf.Hash,
					leafPos: addBase + uint64(i),
					opIndex: uint32(i),
					isAdd:   true,
				}
				cur[shIdx] = pos + 1
			}
		}
	})

	if cap(s.delLeafPosBuf) < int(totalDels) {
		s.delLeafPosBuf = make([]uint64, totalDels)
	}
	delLeafPos := s.delLeafPosBuf[:totalDels]
	if cap(s.delAddIdxBuf) < int(totalDels) {
		s.delAddIdxBuf = make([]int32, totalDels)
	}
	delAddIndex := s.delAddIdxBuf[:totalDels]

	// Batch-aware collision readback: resolves leaves born earlier in this
	// sub-batch directly from read-only blocks/batchNumLeavesAt in O(log B) RAM,
	// falling back to s.collisionReadLeaf for earlier sub-batches / prev window / forest.
	batchBaseLeaf := batchNumLeavesAt[0]
	batchReadLeaf := func(leafPos uint64) (utreexo.Hash, error) {
		if leafPos >= batchBaseLeaf {
			b := sort.Search(B, func(i int) bool {
				return batchNumLeavesAt[i+1] > leafPos
			})
			if b < B {
				idx := leafPos - batchNumLeavesAt[b]
				if idx < uint64(len(blocks[b].Adds)) {
					return blocks[b].Adds[idx].Hash, nil
				}
			}
			return emptyHash, nil
		}
		return s.collisionReadLeaf(leafPos)
	}

	// Single-pass direct 256-sharded posIdx update (zero intermediate Go maps!).
	// Index by pointer (&ops[i]) and copy the 8-byte prefix only on the cold error
	// path so Go's escape analyzer never heap-allocates shardOp per iteration!
	var pass1Err atomic.Value
	s.p1Pool.parallelFor(posShardCount, 4, func(_ int, shIdx int) {
		ops := allShardOps[shardStarts[shIdx]:shardStarts[shIdx+1]]
		if len(ops) == 0 {
			return
		}
		sh := &s.f.posIdx.shards[shIdx]
		for i := range ops {
			if pass1Err.Load() != nil {
				return
			}
			op := &ops[i]
			if !op.isAdd {
				packed, found := sh.pop(op.hash)
				if !found {
					var prefix [8]byte
					copy(prefix[:], op.hash[:8])
					pass1Err.CompareAndSwap(nil, fmt.Errorf("delHash %x not found in forest", prefix[:]))
					return
				}
				delLeafPos[op.opIndex] = unpackLeafPos(packed)
				delAddIndex[op.opIndex] = unpackAddIndex(packed)
			} else {
				packed := packPosAddIndex(op.leafPos, int32(op.opIndex))
				if err := sh.insert(op.hash, packed, batchReadLeaf); err != nil {
					pass1Err.CompareAndSwap(nil, err)
					return
				}
			}
		}
	})
	if v := pass1Err.Load(); v != nil {
		return nil, v.(error)
	}

	// Parallel encode undo records for this batch.
	undoRecs := make([][]byte, B)
	s.p1Pool.parallelFor(B, 16, func(_ int, b int) {
		delLo := batchDelOffsets[b]
		delHi := batchDelOffsets[b+1]
		undoRecs[b] = encodeUndoRecord(
			uint32(len(blocks[b].Adds)),
			batchNumLeavesAt[b],
			delLeafPos[delLo:delHi],
			blocks[b].DelHashes,
		)
	})
	if err := s.undoSpill.appendRecords(undoRecs); err != nil {
		return nil, err
	}

	// Parallel tile-stripe event encoding across P block partitions into
	// worker-local per-stripe buffers, then sequential bulk append in ascending
	// partition order.
	if len(s.stripeWorkers) < pParts {
		s.stripeWorkers = make([]bulkStripeWorkerScratch, pParts)
	}
	layout := s.stripes.layout

	s.p1Pool.parallelFor(pParts, 1, func(_ int, p int) {
		bLo := p * B / pParts
		bHi := (p + 1) * B / pParts
		ws := &s.stripeWorkers[p]
		for si := range ws.stripes {
			if cap(ws.stripes[si].buf) > 8<<20 {
				ws.stripes[si].buf = nil
			} else {
				ws.stripes[si].buf = ws.stripes[si].buf[:0]
			}
			ws.stripes[si].events = 0
			ws.stripes[si].adds = 0
			ws.stripes[si].delSum = delSum256{}
		}

		ensureLocal := func(sIdx int) *bulkStripeLocalBuf {
			if sIdx >= len(ws.stripes) {
				grown := make([]bulkStripeLocalBuf, sIdx+1)
				copy(grown, ws.stripes)
				ws.stripes = grown
			}
			return &ws.stripes[sIdx]
		}

		for b := bLo; b < bHi; b++ {
			relBlk := uint32(baseRelBlk + b)
			delBase := batchDelOffsets[b]
			for j, delH := range blocks[b].DelHashes {
				lp := delLeafPos[delBase+uint32(j)]
				sIdx, sc, _ := layout.stripeOfChunk(lp >> chunkRows)
				baseLeaf := sc << chunkRows
				lb := ensureLocal(sIdx)
				lb.buf = appendWireDel(lb.buf, uint32(lp-baseLeaf), relBlk, uint32(j), delH)
				lb.delSum.addHash(delH)
				lb.events++
			}

			nAdds := len(blocks[b].Adds)
			if nAdds > 0 {
				startLeaf := batchNumLeavesAt[b]
				endLeaf := batchNumLeavesAt[b+1]
				startTile := startLeaf >> tileRows
				endTile := (endLeaf - 1) >> tileRows
				for tid := startTile; tid <= endTile; tid++ {
					sIdx, sc, _ := layout.stripeOfChunk(tid >> tileRows)
					baseLeaf := sc << chunkRows
					lb := ensureLocal(sIdx)
					lb.buf = appendWireTailTouch(lb.buf, uint32((tid<<tileRows)-baseLeaf), relBlk)
					lb.events++
				}

				// Cache stripe lookup across contiguous adds within the same stripe!
				curChunk := startLeaf >> chunkRows
				curSIdx, curSC, curEC := layout.stripeOfChunk(curChunk)
				curBaseLeaf := curSC << chunkRows
				curEndLeaf := curEC << chunkRows
				lb := ensureLocal(curSIdx)

				for i, leaf := range blocks[b].Adds {
					if isZeroHash(leaf.Hash) {
						continue
					}
					lp := startLeaf + uint64(i)
					if lp >= curEndLeaf {
						curSIdx, curSC, curEC = layout.stripeOfChunk(lp >> chunkRows)
						curBaseLeaf = curSC << chunkRows
						curEndLeaf = curEC << chunkRows
						lb = ensureLocal(curSIdx)
					}
					lb.buf = appendWireAdd(lb.buf, uint32(lp-curBaseLeaf), relBlk, leaf.Hash)
					lb.events++
					lb.adds++
				}
			}
		}
	})

	s.stripes.mu.Lock()
	for p := 0; p < pParts; p++ {
		ws := &s.stripeWorkers[p]
		for sIdx := range ws.stripes {
			lb := &ws.stripes[sIdx]
			if lb.events == 0 {
				continue
			}
			sc, _ := layout.chunkRangeOfStripe(sIdx)
			sw, err := s.stripes.getStripe(sc)
			if err != nil {
				s.stripes.mu.Unlock()
				return nil, err
			}
			if err := sw.appendRaw(lb.buf, lb.events, lb.adds, lb.delSum); err != nil {
				s.stripes.mu.Unlock()
				return nil, err
			}
		}
	}
	s.stripes.mu.Unlock()

	// Update window-level metadata and build return addIndexes backed by ONE slice.
	s.numLeavesAt = append(s.numLeavesAt, batchNumLeavesAt[1:]...)
	for b := 0; b < B; b++ {
		s.delCounts = append(s.delCounts, uint32(len(blocks[b].DelHashes)))
	}

	addIndexes := make([][]int32, B)
	if totalDels > 0 {
		flat := make([]int32, totalDels)
		copy(flat, delAddIndex)
		for b := 0; b < B; b++ {
			delLo := batchDelOffsets[b]
			delHi := batchDelOffsets[b+1]
			if delHi > delLo {
				addIndexes[b] = flat[delLo:delHi]
			}
		}
	}
	return addIndexes, nil
}

// Abort cancels an unsealed BulkSession, rolls back any posIdx modifications
// made by this session, and removes scratch files.
func (s *BulkSession) Abort() error {
	if s.sealed || s.aborted {
		return nil
	}
	s.aborted = true
	if s.p1Pool != nil {
		s.p1Pool.close()
	}
	s.shardOpsBuf = nil
	s.delLeafPosBuf = nil
	s.delAddIdxBuf = nil
	s.stripeWorkers = nil
	_ = s.stripes.closeAll()
	s.undoSpill.close()
	if s.ownsDir {
		_ = os.RemoveAll(s.scratchDir)
	}

	s.f.mu.Lock()
	if s.f.bulkPosOwner == s {
		s.f.bulkPosOwner = nil
	}
	var rbErr error
	// Only rebuild posIdx if no previous window is still pending execution;
	// if prev is still executing, wait for prev before rebuilding.
	if s.prev != nil {
		s.f.mu.Unlock()
		<-s.prev.doneCh
		s.f.mu.Lock()
	}
	rbErr = s.f.rebuildPosIndexFromStateLocked()
	s.f.mu.Unlock()
	return rbErr
}

// SealPass1 flushes and closes all Pass-1 stripe writers and releases ownership
// of posIdx so the next super-window (BeginNextBulkWindow) can overlap its
// Pass 1 immediately while this BulkWindow runs Execute (Pass 2 + Pass 3).
func (s *BulkSession) SealPass1() (*BulkWindow, error) {
	if s.sealed || s.aborted {
		return nil, fmt.Errorf("BulkSession already sealed or aborted")
	}
	if s.p1Pool != nil {
		s.p1Pool.close()
	}
	s.shardOpsBuf = nil
	s.delLeafPosBuf = nil
	s.delAddIdxBuf = nil
	s.stripeWorkers = nil
	sealedStripes, err := s.stripes.sealAll()
	if err != nil {
		return nil, err
	}
	if err := s.undoSpill.seal(); err != nil {
		return nil, err
	}
	s.sealed = true

	numBlocks := len(s.numLeavesAt) - 1
	finalNumLeaves := s.numLeavesAt[numBlocks]

	w := &BulkWindow{
		f:              s.f,
		prev:           s.prev,
		opts:           s.opts,
		scratchDir:     s.scratchDir,
		ownsDir:        s.ownsDir,
		baseNumLeaves:  s.baseNumLeaves,
		baseNumBlocks:  s.baseNumBlocks,
		finalNumLeaves: finalNumLeaves,
		numBlocks:      numBlocks,
		numLeavesAt:    s.numLeavesAt,
		delCounts:      s.delCounts,
		layout:         s.stripes.layout,
		stripes:        sealedStripes,
		undoSpill:      s.undoSpill,
		state:          bulkStateSealed,
		doneCh:         make(chan struct{}),
	}

	// Hand off posIdx ownership so Window W+1 can start immediately!
	s.f.mu.Lock()
	if s.f.bulkPosOwner == s {
		s.f.bulkPosOwner = nil
	}
	s.f.mu.Unlock()

	return w, nil
}

// BulkWindow represents a sealed Pass-1 super-window ready for Execute (Pass 2 +
// Pass 3) and atomic Forest commit.
type BulkWindow struct {
	f          *Forest
	prev       *BulkWindow
	opts       BulkOptions
	scratchDir string
	ownsDir    bool

	baseNumLeaves  uint64
	baseNumBlocks  uint64
	finalNumLeaves uint64
	numBlocks      int
	numLeavesAt    []uint64
	delCounts      []uint32
	layout         stripeLayout
	stripes        []sealedStripe
	undoSpill      *undoSpillBuf

	stateMu sync.RWMutex
	state   bulkWindowState
	doneCh  chan struct{}
}

// NumBlocks returns the number of blocks ingested into this window.
func (w *BulkWindow) NumBlocks() int {
	return w.numBlocks
}

// FinalNumLeaves returns the forest leaf count at the end of this window.
func (w *BulkWindow) FinalNumLeaves() uint64 {
	return w.finalNumLeaves
}

// readLeafForNextWindow resolves a rare 72-bit posIdx collision in Window W+1
// that points at a leaf born inside Window W.
func (w *BulkWindow) readLeafForNextWindow(leafPos uint64) (utreexo.Hash, error) {
	w.stateMu.RLock()
	st := w.state
	if st == bulkStateSealed {
		// Execute hasn't started yet; stripe file is still intact on disk.
		sIdx, _, _ := w.layout.stripeOfChunk(leafPos >> chunkRows)
		var path string
		var baseLeaf uint64
		if sIdx < len(w.stripes) {
			path = w.stripes[sIdx].path
			baseLeaf = w.stripes[sIdx].baseLeaf
		}
		if path == "" {
			w.stateMu.RUnlock()
			return emptyHash, nil
		}
		h, _, err := scanStripeForLeafAdd(path, uint32(leafPos-baseLeaf))
		w.stateMu.RUnlock()
		return h, err
	}
	w.stateMu.RUnlock()

	if st == bulkStateExecuting {
		<-w.doneCh
		w.stateMu.RLock()
		st = w.state
		w.stateMu.RUnlock()
	}

	if st == bulkStateAborted {
		return emptyHash, fmt.Errorf("previous bulk window aborted")
	}

	// Committed: read directly from Forest under RLock.
	w.f.mu.RLock()
	h, err := w.f.readLeafHashLocked(leafPos)
	w.f.mu.RUnlock()
	return h, err
}

// Abort aborts a sealed BulkWindow that has not yet been executed, rolling back
// f.posIdx and removing scratch files.
func (w *BulkWindow) Abort() error {
	w.stateMu.Lock()
	if w.state != bulkStateSealed {
		w.stateMu.Unlock()
		return nil
	}
	w.state = bulkStateAborted
	close(w.doneCh)
	w.stateMu.Unlock()

	w.undoSpill.close()
	if w.ownsDir {
		_ = os.RemoveAll(w.scratchDir)
	}

	w.f.mu.Lock()
	err := w.f.rebuildPosIndexFromStateLocked()
	w.f.mu.Unlock()
	return err
}

// Close removes the temporary scratch directory for this window.
func (w *BulkWindow) Close() error {
	w.undoSpill.close()
	if w.ownsDir && w.scratchDir != "" {
		return os.RemoveAll(w.scratchDir)
	}
	return nil
}

type bulkT2Event struct {
	blk       uint32
	chunkID   uint64
	hasDel    bool
	hasUpdate bool
	isAppend  bool
	newRoot   utreexo.Hash
}

type bulkTail0Update struct {
	blk  uint32
	data tailRoots8
}

type bulkTail1Update struct {
	blk  uint32
	data tailRoots8
}

type bulkFinalTile struct {
	tileID uint64
	mask   mask256
	hashes []utreexo.Hash
	root   utreexo.Hash
}

type bulkFinalChunk struct {
	chunkID uint64
	ch      *subtree256 // nil if empty
	root    utreexo.Hash
}

type bulkChunkPosEntry struct {
	chunkID uint32
	cPos    uint64
}

// bulkTileProofSpan indexes pointer-free flat arenas inside bulkChunkScratch,
// eliminating millions of tiny per-tile-block slice allocations in Pass 2.
type bulkTileProofSpan struct {
	callerLo, callerHi uint32
	targLo, targHi     uint32
	fragLo, fragHi     uint32
}

type bulkChunkScratch struct {
	tile            subtree256
	localTargsBuf   []localTarget
	localFragsBuf   []localProofFrag
	chunkT1Events   []tier1Event
	chunkTileProofs []bulkTileProofSpan
	tpCallers       []uint32
	tpLocals        []uint8
	tpTargs         []localTarget
	tpFrags         []localProofFrag
	cTargsBuf       []localTarget
	cFragsBuf       []localProofFrag
	dTargsBuf       []bulkDirectTarg
	dFragsBuf       []proofFragment
	crTargsBuf      []bulkChunkRelTarg
	crFragsBuf      []bulkChunkRelFrag
	curBucketBuf    []byte
}

func (s *bulkChunkScratch) resetForChunk() {
	s.localTargsBuf = s.localTargsBuf[:0]
	s.localFragsBuf = s.localFragsBuf[:0]
	s.chunkT1Events = s.chunkT1Events[:0]
	s.chunkTileProofs = s.chunkTileProofs[:0]
	s.tpCallers = s.tpCallers[:0]
	s.tpLocals = s.tpLocals[:0]
	s.tpTargs = s.tpTargs[:0]
	s.tpFrags = s.tpFrags[:0]
	s.cTargsBuf = s.cTargsBuf[:0]
	s.cFragsBuf = s.cFragsBuf[:0]
	s.dTargsBuf = s.dTargsBuf[:0]
	s.dFragsBuf = s.dFragsBuf[:0]
	s.crTargsBuf = s.crTargsBuf[:0]
	s.crFragsBuf = s.crFragsBuf[:0]
	if cap(s.curBucketBuf) > 2<<20 {
		s.curBucketBuf = nil
	} else {
		s.curBucketBuf = s.curBucketBuf[:0]
	}
}

// Execute runs Pass 2 (ascending-chunk fused Tier-0 + Tier-1 lifetime replay
// with 256-bit delHash verification) concurrently with Pass 3 (ascending-chunk
// watermark Tier-2 topTree replay + canonical BIP-0181 proof assembly), streams
// buckets to onRange in strictly ascending block order, and commits the entire
// window atomically into f.
func (w *BulkWindow) Execute(
	onRange func(startBlk, endBlk int, results []BlockResult) error,
) error {
	// If overlapped with a previous window, wait for prev to commit first.
	if w.prev != nil {
		<-w.prev.doneCh
		w.prev.stateMu.RLock()
		prevSt := w.prev.state
		w.prev.stateMu.RUnlock()
		if prevSt != bulkStateCommitted {
			return w.Abort()
		}
	}

	w.stateMu.Lock()
	if w.state != bulkStateSealed {
		w.stateMu.Unlock()
		return fmt.Errorf("BulkWindow already executed or aborted")
	}
	w.state = bulkStateExecuting
	w.stateMu.Unlock()

	committed := false
	defer func() {
		w.stateMu.Lock()
		if committed {
			w.state = bulkStateCommitted
		} else {
			w.state = bulkStateAborted
		}
		close(w.doneCh)
		w.stateMu.Unlock()
	}()

	B := w.numBlocks
	if B == 0 {
		committed = true
		return nil
	}

	// Snapshot read-only pre-window Forest state under f.mu.RLock().
	// No other writer mutates f.tiles/f.tailTile/f.mid/f.top until commit below.
	w.f.mu.RLock()
	if w.f.numLeaves != w.baseNumLeaves {
		w.f.mu.RUnlock()
		return fmt.Errorf("BulkWindow baseNumLeaves %d != forest numLeaves %d", w.baseNumLeaves, w.f.numLeaves)
	}
	initTailTile := w.f.tailTile
	workTop := w.f.top.clone()
	var initTailChunkCopy *subtree256
	if w.opts.GenerateRoots && ((w.baseNumLeaves>>tileRows)&(tileLeaves-1)) != 0 {
		if ch := w.f.mid.getTailChunk(w.baseNumLeaves >> chunkRows); ch != nil {
			cp := *ch
			initTailChunkCopy = &cp
		}
	}
	w.f.mu.RUnlock()

	winInitNumLeaves := w.baseNumLeaves
	winFinalNumLeaves := w.finalNumLeaves
	winInitTailTileID := winInitNumLeaves >> tileRows
	winInitTailRem := winInitNumLeaves & (tileLeaves - 1)
	winFinalTailTileID := winFinalNumLeaves >> tileRows
	winFinalTailRem := winFinalNumLeaves & (tileLeaves - 1)

	// Capture pre-window Tier-0 and Tier-1 tail roots for Pass 3 carry-forward.
	var initTail0 tailRoots8
	var initTail1 tailRoots8
	if w.opts.GenerateRoots {
		if winInitTailRem != 0 {
			for r := int(tileRows) - 1; r >= 0; r-- {
				if (winInitTailRem>>uint(r))&1 == 0 {
					continue
				}
				initTail0.roots[initTail0.count] = initTailTile.nodeHash(uint8(r), uint16((winInitTailRem>>uint(r))&^1))
				initTail0.count++
			}
		}
		if initTailTiles := (winInitNumLeaves >> tileRows) & (tileLeaves - 1); initTailTiles != 0 {
			ch := initTailChunkCopy
			for r := int(tileRows) - 1; r >= 0; r-- {
				if (initTailTiles>>uint(r))&1 == 0 {
					continue
				}
				if ch != nil {
					initTail1.roots[initTail1.count] = ch.nodeHash(uint8(r), uint16((initTailTiles>>uint(r))&^1))
				}
				initTail1.count++
			}
		}
	}

	K := w.opts.BlockBucketSize
	numBuckets := (B + K - 1) / K

	// Per-bucket fragment files (only used when GenerateProofs == true).
	var fragBuckets []*fragBucketWriter
	if w.opts.GenerateProofs {
		fragBuckets = make([]*fragBucketWriter, numBuckets)
		for k := 0; k < numBuckets; k++ {
			fragBuckets[k] = newFragBucketWriter(filepath.Join(w.scratchDir, fmt.Sprintf("blk_%06d.frag", k)))
		}
	}

	// Pass 2 -> Pass 3 ascending-chunk watermark coordination.
	var pass3Mu sync.Mutex
	pass3Cond := sync.NewCond(&pass3Mu)
	var cDone uint64
	hasCDone := false
	pass2AllDone := false
	var aborted atomic.Bool
	var pass3Err error

	bucketT2 := make([][]bulkT2Event, numBuckets)
	bucketTail0 := make([][]bulkTail0Update, numBuckets)
	bucketTail1 := make([][]bulkTail1Update, numBuckets)

	var pass3Wg sync.WaitGroup
	if w.opts.GenerateRoots {
		pass3Wg.Add(1)
		go func() {
			defer pass3Wg.Done()
			p3Workers := w.f.opts.workers
			if p3Workers < 1 {
				p3Workers = 1
			}
			curTail0 := initTail0
			curTail1 := initTail1
			nextBucket := 0

			// 1-slot ordered background store goroutine so onRange (proof/target/roots
			// encoding & StoreBatchFramed) overlaps concurrently with Pass 3's
			// workTop + frag read + proof assembly for bucket k+1!
			type pass3StoreItem struct {
				bLo, bHi int
				results  []BlockResult
			}
			var storeCh chan pass3StoreItem
			var storeWg sync.WaitGroup
			var storeErr atomic.Value
			if onRange != nil {
				storeCh = make(chan pass3StoreItem, 1)
				storeWg.Add(1)
				go func() {
					defer storeWg.Done()
					for item := range storeCh {
						if storeErr.Load() != nil {
							item.results = nil
							continue
						}
						if err := onRange(item.bLo, item.bHi, item.results); err != nil {
							storeErr.CompareAndSwap(nil, err)
							aborted.Store(true)
							pass3Mu.Lock()
							pass3Cond.Broadcast()
							pass3Mu.Unlock()
						}
						item.results = nil
					}
				}()
			}
			finishStore := func() {
				if storeCh != nil {
					close(storeCh)
					storeWg.Wait()
					storeCh = nil
					if v := storeErr.Load(); v != nil && pass3Err == nil {
						pass3Err = v.(error)
					}
				}
			}
			defer finishStore()

			for nextBucket < numBuckets {
				bLo := nextBucket * K
				bHi := bLo + K
				if bHi > B {
					bHi = B
				}
				needLeaves := w.numLeavesAt[bHi]
				var needChunk uint64
				if needLeaves > 0 {
					needChunk = (needLeaves - 1) >> chunkRows
				}

				pass3Mu.Lock()
				for !aborted.Load() && !pass2AllDone &&
					(needLeaves > 0 && (!hasCDone || cDone < needChunk)) {
					pass3Cond.Wait()
				}
				if aborted.Load() {
					pass3Mu.Unlock()
					return
				}
				t2Evs := bucketT2[nextBucket]
				t0Ups := bucketTail0[nextBucket]
				t1Ups := bucketTail1[nextBucket]
				bucketT2[nextBucket] = nil
				bucketTail0[nextBucket] = nil
				bucketTail1[nextBucket] = nil
				pass3Mu.Unlock()

				results, err := w.runPass3Bucket(
					nextBucket, bLo, bHi,
					&workTop, &curTail0, &curTail1,
					t2Evs, t0Ups, t1Ups,
					fragBuckets, p3Workers,
				)
				if err != nil {
					pass3Err = err
					aborted.Store(true)
					return
				}
				if storeCh != nil {
					if aborted.Load() {
						return
					}
					storeCh <- pass3StoreItem{bLo: bLo, bHi: bHi, results: results}
				}
				nextBucket++
			}
		}()
	}

	// Collect final tile/chunk/tail results across all stripes for atomic commit.
	var allFinalTiles []bulkFinalTile
	var allFinalChunks []bulkFinalChunk
	var finalTailPtr *subtree256
	var pass2Err error

	workers := w.f.opts.workers
	if workers < 1 {
		workers = 1
	}
	workerScratch := make([]bulkChunkScratch, workers)

	// 1-ahead asynchronous stripe pre-reader so reading/decoding stripe s+1
	// overlaps completely with Pass-2 sorting and hashing on stripe s!
	type prefetchedStripe struct {
		st        sealedStripe
		events    []bulkStripeEvent
		addHashes []utreexo.Hash
		err       error
	}
	stripeCh := make(chan prefetchedStripe, 1)
	stopReader := make(chan struct{})
	var readerWg sync.WaitGroup
	readerWg.Add(1)
	go func() {
		defer readerWg.Done()
		defer close(stripeCh)
		for _, st := range w.stripes {
			select {
			case <-stopReader:
				return
			default:
			}
			var ps prefetchedStripe
			ps.st = st
			if st.events > 0 {
				events, addHashes, err := readSealedStripe(st)
				if st.path != "" {
					_ = os.Remove(st.path)
				}
				ps.events = events
				ps.addHashes = addHashes
				ps.err = err
			}
			select {
			case stripeCh <- ps:
			case <-stopReader:
				return
			}
			if ps.err != nil {
				return
			}
		}
	}()
	defer func() {
		close(stopReader)
		// Drain buffered item (if any) so reader goroutine never blocks.
		for range stripeCh {
		}
		readerWg.Wait()
	}()

	// =========================================================================
	// PASS 2: Process Stripes 0..S-1 in Strictly Ascending chunkID Order
	// =========================================================================
	for ps := range stripeCh {
		if aborted.Load() {
			break
		}
		st := ps.st
		if st.events > 0 {
			if ps.err != nil {
				pass2Err = fmt.Errorf("read stripe %d: %w", st.idx, ps.err)
				aborted.Store(true)
				break
			}
			events := ps.events
			addHashes := ps.addHashes
			ps.events = nil
			ps.addHashes = nil

			// Parallel sample-sort + L1-cache tile counting sort by 64-bit key.
			events = sortBulkStripeEventsParallel(w.f.pool, events)

			// Partition into contiguous tile spans and chunk spans.
			type tileSpan struct {
				tileID uint64
				lo, hi int
			}
			type chunkSpan struct {
				chunkID uint64
				tileLo  int
				tileHi  int
			}

			tileSpans := make([]tileSpan, 0, len(events)/8+1)
			for i := 0; i < len(events); {
				relTile := events[i].relTile()
				j := i + 1
				for j < len(events) && events[j].relTile() == relTile {
					j++
				}
				tid := (st.baseLeaf >> tileRows) + uint64(relTile)
				tileSpans = append(tileSpans, tileSpan{tileID: tid, lo: i, hi: j})
				i = j
			}

			chunkSpans := make([]chunkSpan, 0, len(tileSpans)/4+1)
			for i := 0; i < len(tileSpans); {
				cid := tileSpans[i].tileID >> tileRows
				j := i + 1
				for j < len(tileSpans) && (tileSpans[j].tileID>>tileRows) == cid {
					j++
				}
				chunkSpans = append(chunkSpans, chunkSpan{chunkID: cid, tileLo: i, tileHi: j})
				i = j
			}

			// Coalesced batch prefetch of touched pre-window full tiles.
			initTiles := make([]compactTile, len(tileSpans))
			if winInitTailTileID > 0 && len(tileSpans) > 0 {
				prefetchIDs := make([]uint64, len(tileSpans))
				for idx, sp := range tileSpans {
					prefetchIDs[idx] = sp.tileID
				}
				if err := w.f.tiles.prefetchBatch(prefetchIDs, winInitTailTileID, &w.f.mid, initTiles); err != nil {
					pass2Err = fmt.Errorf("pass 2 prefetch stripe %d: %w", st.idx, err)
					aborted.Store(true)
					break
				}
			}

			type chunkWorkerOut struct {
				chunkID      uint64
				finalChunk   *subtree256
				finalRoot    utreexo.Hash
				finalTiles   []bulkFinalTile
				finalTail    *subtree256
				t2Events     []bulkT2Event
				tail0Updates []bulkTail0Update
				tail1Updates []bulkTail1Update
				delSum       delSum256
			}
			chunkOuts := make([]chunkWorkerOut, len(chunkSpans))
			var stripeErr atomic.Value

			// Schedule chunks largest-first (by event count) so dense chunks
			// start at t=0 and tiny chunks fill in the tail, eliminating
			// straggler waits at the stripe barrier while keeping chunkOuts in
			// strictly ascending chunkID order!
			chunkOrder := make([]int, len(chunkSpans))
			chunkEvCount := make([]int, len(chunkSpans))
			for ci, cs := range chunkSpans {
				chunkOrder[ci] = ci
				chunkEvCount[ci] = tileSpans[cs.tileHi-1].hi - tileSpans[cs.tileLo].lo
			}
			slices.SortFunc(chunkOrder, func(a, b int) int {
				if chunkEvCount[a] > chunkEvCount[b] {
					return -1
				}
				if chunkEvCount[a] < chunkEvCount[b] {
					return 1
				}
				return 0
			})

			w.f.pool.parallelFor(len(chunkSpans), 1, func(wid int, taskIdx int) {
				if stripeErr.Load() != nil || aborted.Load() {
					return
				}
				ci := chunkOrder[taskIdx]
				cs := chunkSpans[ci]
				cid := cs.chunkID
				out := &chunkOuts[ci]
				out.chunkID = cid

				sc := &workerScratch[wid]
				sc.resetForChunk()
				tile := &sc.tile

				// Per-bucket local staging for rare partial-tail direct records.
				var directBucketBuf map[int][]byte
				appendToBucket := func(bucketIdx int, rec []byte) error {
					if len(rec) == 0 {
						return nil
					}
					return fragBuckets[bucketIdx].appendBytes(rec)
				}

				// Per-tile final exports for this chunk. Using right-sized
				// pointer-free slices avoids pinning whole multi-MB arenas in
				// Nursery/Cold LRU after Flush().
				tileCount := cs.tileHi - cs.tileLo
				out.finalTiles = make([]bulkFinalTile, 0, tileCount)
				var exportBuf [tileLeaves]utreexo.Hash

				// ---------------------------------------------------------
				// TIER 0: Replay every touched tile in chunk cid
				// ---------------------------------------------------------
				for ti := cs.tileLo; ti < cs.tileHi; ti++ {
					sp := tileSpans[ti]
					tid := sp.tileID
					evs := events[sp.lo:sp.hi]

					if tid < winInitTailTileID {
						ct := initTiles[ti]
						if ct.mask.isEmpty() {
							tile.reset()
						} else {
							tile.loadCompact(ct.mask, ct.hashes)
						}
					} else if tid == winInitTailTileID && winInitTailRem != 0 {
						*tile = initTailTile
					} else {
						tile.reset()
					}

					if !w.opts.GenerateRoots {
						// Fast-forward mode: verify every evDel check32 & delSum
						// against the leaf hash present at that block, apply all
						// dels/adds in chronological order, and rebuildAll ONCE!
						for _, ev := range evs {
							switch ev.kind() {
							case bulkEvDel:
								local := ev.localLeaf()
								if !tile.m0.has(local) {
									stripeErr.CompareAndSwap(nil, fmt.Errorf("block %d: missing leaf at tile %d local %d", ev.blk(), tid, local))
									return
								}
								lh := tile.leafHash(local)
								if binary.LittleEndian.Uint32(lh[9:13]) != ev.arg1 {
									stripeErr.CompareAndSwap(nil, fmt.Errorf("block %d: delHash check32 mismatch at tile %d local %d", ev.blk(), tid, local))
									return
								}
								out.delSum.addHash(lh)
								tile.setLeaf(local, emptyHash)
							case bulkEvAdd:
								local := ev.localLeaf()
								tile.setLeaf(local, addHashes[ev.arg0])
							}
						}
						tile.rebuildAll()
					} else {
						// Full proof or per-block roots mode: replay per block.
						for ei := 0; ei < len(evs); {
							blk := evs[ei].blk()
							ej := ei + 1
							for ej < len(evs) && evs[ej].blk() == blk {
								ej++
							}

							nBefore := w.numLeavesAt[blk]
							nAfter := w.numLeavesAt[blk+1]
							fullBefore := tid < (nBefore >> tileRows)
							fullAfter := tid < (nAfter >> tileRows)

							var delMask mask256
							delCount := 0
							for k := ei; k < ej; k++ {
								if evs[k].kind() != bulkEvDel {
									break
								}
								local := evs[k].localLeaf()
								if !tile.m0.has(local) {
									stripeErr.CompareAndSwap(nil, fmt.Errorf("block %d: missing leaf at tile %d local %d", blk, tid, local))
									return
								}
								lh := tile.leafHash(local)
								if binary.LittleEndian.Uint32(lh[9:13]) != evs[k].arg1 {
									stripeErr.CompareAndSwap(nil, fmt.Errorf("block %d: delHash check32 mismatch at tile %d local %d", blk, tid, local))
									return
								}
								out.delSum.addHash(lh)
								delMask.set(local)
								delCount++
							}

							var tileProofIdx int32 = -1
							if delCount > 0 && w.opts.GenerateProofs {
								if !fullBefore {
									// Partial tail tile at N_b -> Direct Kind-0 record.
									tailLeaves := nBefore & (tileLeaves - 1)
									var localPos [tileLeaves]uint64
									sc.dFragsBuf = sc.dFragsBuf[:0]
									for r := int(tileRows) - 1; r >= 0; r-- {
										if (tailLeaves>>uint(r))&1 == 0 {
											continue
										}
										rootIdx := uint16((tailLeaves >> uint(r)) &^ 1)
										anchor := rootPosition63(nBefore, uint8(r))
										sc.localTargsBuf = sc.localTargsBuf[:0]
										sc.localFragsBuf = sc.localFragsBuf[:0]
										tile.proveSubtree(uint8(r), rootIdx, delMask, &sc.localTargsBuf, &sc.localFragsBuf)
										for _, t := range sc.localTargsBuf {
											localPos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
										}
										for _, pf := range sc.localFragsBuf {
											sc.dFragsBuf = append(sc.dFragsBuf, proofFragment{
												pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
												hash: pf.hash,
											})
										}
									}
									sc.dTargsBuf = sc.dTargsBuf[:0]
									for k := 0; k < delCount; k++ {
										local := evs[ei+k].localLeaf()
										sc.dTargsBuf = append(sc.dTargsBuf, bulkDirectTarg{
											callerIdx: evs[ei+k].arg0,
											pos63:     localPos[local],
										})
									}
									bIdx := int(blk) / K
									relInB := uint16(int(blk) - bIdx*K)
									if directBucketBuf == nil {
										directBucketBuf = make(map[int][]byte, 4)
									}
									dbuf := appendDirectFragRecord(directBucketBuf[bIdx], relInB, sc.dTargsBuf, sc.dFragsBuf)
									if len(dbuf) >= 64<<10 {
										if err := appendToBucket(bIdx, dbuf); err != nil {
											stripeErr.CompareAndSwap(nil, err)
											return
										}
										dbuf = dbuf[:0]
									}
									directBucketBuf[bIdx] = dbuf
								} else {
									// Full tile at N_b -> append into pointer-free flat arenas
									// for immediate Tier-1 fusion!
									sc.localTargsBuf = sc.localTargsBuf[:0]
									sc.localFragsBuf = sc.localFragsBuf[:0]
									tile.proveSubtree(tileRows, 0, delMask, &sc.localTargsBuf, &sc.localFragsBuf)

									cLo := uint32(len(sc.tpCallers))
									for k := 0; k < delCount; k++ {
										sc.tpCallers = append(sc.tpCallers, evs[ei+k].arg0)
										sc.tpLocals = append(sc.tpLocals, evs[ei+k].localLeaf())
									}
									cHi := uint32(len(sc.tpCallers))

									tLo := uint32(len(sc.tpTargs))
									sc.tpTargs = append(sc.tpTargs, sc.localTargsBuf...)
									tHi := uint32(len(sc.tpTargs))

									fLo := uint32(len(sc.tpFrags))
									sc.tpFrags = append(sc.tpFrags, sc.localFragsBuf...)
									fHi := uint32(len(sc.tpFrags))

									tileProofIdx = int32(len(sc.chunkTileProofs))
									sc.chunkTileProofs = append(sc.chunkTileProofs, bulkTileProofSpan{
										callerLo: cLo,
										callerHi: cHi,
										targLo:   tLo,
										targHi:   tHi,
										fragLo:   fLo,
										fragHi:   fHi,
									})
								}
							}

							// Apply combined dels + adds in ONE dirty rehash pass.
							dirty := delMask
							for k := ei; k < ei+delCount; k++ {
								tile.setLeaf(evs[k].localLeaf(), emptyHash)
							}
							for k := ei + delCount; k < ej; k++ {
								if evs[k].kind() == bulkEvAdd {
									local := evs[k].localLeaf()
									tile.setLeaf(local, addHashes[evs[k].arg0])
									dirty.set(local)
								}
							}
							if !dirty.isEmpty() {
								tile.updateDirty(dirty)
							}

							if fullAfter {
								sc.chunkT1Events = append(sc.chunkT1Events, tier1Event{
									chunkID:    cid,
									blk:        blk,
									localTile:  uint8(tid & (tileLeaves - 1)),
									hasDel:     fullBefore && delCount > 0,
									hasUpdate:  true,
									isComplete: !fullBefore,
									newRoot:    tile.root(),
									tileDelRef: tileProofIdx,
								})
							} else if tid == (nAfter>>tileRows) && (nAfter&(tileLeaves-1)) != 0 {
								tailLeaves := nAfter & (tileLeaves - 1)
								var tr tailRoots8
								for r := int(tileRows) - 1; r >= 0; r-- {
									if (tailLeaves>>uint(r))&1 == 0 {
										continue
									}
									rootIdx := uint16((tailLeaves >> uint(r)) &^ 1)
									tr.roots[tr.count] = tile.nodeHash(uint8(r), rootIdx)
									tr.count++
								}
								out.tail0Updates = append(out.tail0Updates, bulkTail0Update{
									blk:  blk,
									data: tr,
								})
							}

							ei = ej
						}
					}

					// Export final post-window tile state ONCE into a right-sized
					// pointer-free slice (no arena pinning across LRU evictions).
					if tid == winFinalTailTileID && winFinalTailRem != 0 {
						cp := new(subtree256)
						*cp = *tile
						out.finalTail = cp
					} else if tid < winFinalTailTileID {
						mask, live := tile.exportCompact(exportBuf[:0])
						var hs []utreexo.Hash
						if len(live) > 0 {
							hs = make([]utreexo.Hash, len(live))
							copy(hs, live)
						}
						out.finalTiles = append(out.finalTiles, bulkFinalTile{
							tileID: tid,
							mask:   mask,
							hashes: hs,
							root:   tile.root(),
						})
					}
				}

				// Flush any Tier-0 partial-tail direct fragment records.
				for bIdx, buf := range directBucketBuf {
					if err := appendToBucket(bIdx, buf); err != nil {
						stripeErr.CompareAndSwap(nil, err)
						return
					}
				}

				// ---------------------------------------------------------
				// TIER 1 (FUSED): Replay chunk cid immediately in L2/L3 cache!
				// ---------------------------------------------------------
				ch := new(subtree256)
				if _, err := w.f.mid.loadChunkInto(cid, ch); err != nil {
					stripeErr.CompareAndSwap(nil, err)
					return
				}

				if !w.opts.GenerateRoots {
					var dirty mask256
					for _, ft := range out.finalTiles {
						lt := uint8(ft.tileID & (tileLeaves - 1))
						ch.setLeaf(lt, ft.root)
						dirty.set(lt)
					}
					if !dirty.isEmpty() {
						ch.updateDirty(dirty)
					}
					if !ch.isEmpty() {
						out.finalChunk = ch
						out.finalRoot = ch.root()
					}
					return
				}

				chunkT1Events := sc.chunkT1Events
				if len(chunkT1Events) == 0 {
					// Chunk only had partial tail tile activity (no full tiles yet).
					if !ch.isEmpty() {
						out.finalChunk = ch
						out.finalRoot = ch.root()
					}
					return
				}

				slices.SortFunc(chunkT1Events, func(a, b tier1Event) int {
					if a.blk != b.blk {
						if a.blk < b.blk {
							return -1
						}
						return 1
					}
					if a.localTile < b.localTile {
						return -1
					}
					if a.localTile > b.localTile {
						return 1
					}
					return 0
				})

				curBucket := -1
				flushCurBucket := func() error {
					if curBucket >= 0 && len(sc.curBucketBuf) > 0 {
						if err := appendToBucket(curBucket, sc.curBucketBuf); err != nil {
							return err
						}
						sc.curBucketBuf = sc.curBucketBuf[:0]
					}
					return nil
				}

				for ei := 0; ei < len(chunkT1Events); {
					blk := chunkT1Events[ei].blk
					ej := ei + 1
					for ej < len(chunkT1Events) && chunkT1Events[ej].blk == blk {
						ej++
					}

					nBefore := w.numLeavesAt[blk]
					nAfter := w.numLeavesAt[blk+1]
					fullBefore := cid < (nBefore >> chunkRows)
					fullAfter := cid < (nAfter >> chunkRows)

					var delTileMask mask256
					delTileCount := 0
					for k := ei; k < ej; k++ {
						if chunkT1Events[k].hasDel {
							delTileMask.set(chunkT1Events[k].localTile)
							delTileCount++
						}
					}

					if delTileCount > 0 && w.opts.GenerateProofs {
						bIdx := int(blk) / K
						if bIdx != curBucket {
							if err := flushCurBucket(); err != nil {
								stripeErr.CompareAndSwap(nil, err)
								return
							}
							curBucket = bIdx
						}
						relInB := uint16(int(blk) - bIdx*K)

						if !fullBefore {
							// Partial tail chunk at N_b: anchor Tier-1 directly at
							// rootPosition63(N_b, 8+r) and stitch Tier-0 right here
							// into one Kind-0 direct record!
							tailTiles := (nBefore >> tileRows) & (tileLeaves - 1)
							var localTilePos [tileLeaves]uint64
							sc.dTargsBuf = sc.dTargsBuf[:0]
							sc.dFragsBuf = sc.dFragsBuf[:0]
							for r := int(tileRows) - 1; r >= 0; r-- {
								if (tailTiles>>uint(r))&1 == 0 {
									continue
								}
								rootIdx := uint16((tailTiles >> uint(r)) &^ 1)
								anchor := rootPosition63(nBefore, tileRows+uint8(r))
								sc.cTargsBuf = sc.cTargsBuf[:0]
								sc.cFragsBuf = sc.cFragsBuf[:0]
								ch.proveSubtree(uint8(r), rootIdx, delTileMask, &sc.cTargsBuf, &sc.cFragsBuf)
								for _, t := range sc.cTargsBuf {
									localTilePos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
								}
								for _, pf := range sc.cFragsBuf {
									sc.dFragsBuf = append(sc.dFragsBuf, proofFragment{
										pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
										hash: pf.hash,
									})
								}
							}
							for k := ei; k < ej; k++ {
								if !chunkT1Events[k].hasDel {
									continue
								}
								tPos := localTilePos[chunkT1Events[k].localTile]
								sp := sc.chunkTileProofs[chunkT1Events[k].tileDelRef]
								var localPos [tileLeaves]uint64
								for _, t := range sc.tpTargs[sp.targLo:sp.targHi] {
									localPos[t.localIdx] = (tPos << t.relDepth) | uint64(t.relBits)
								}
								for _, pf := range sc.tpFrags[sp.fragLo:sp.fragHi] {
									sc.dFragsBuf = append(sc.dFragsBuf, proofFragment{
										pos:  (tPos << pf.relDepth) | uint64(pf.relBits),
										hash: pf.hash,
									})
								}
								callers := sc.tpCallers[sp.callerLo:sp.callerHi]
								locals := sc.tpLocals[sp.callerLo:sp.callerHi]
								for di, caller := range callers {
									sc.dTargsBuf = append(sc.dTargsBuf, bulkDirectTarg{
										callerIdx: caller,
										pos63:     localPos[locals[di]],
									})
								}
							}
							sc.curBucketBuf = appendDirectFragRecord(sc.curBucketBuf, relInB, sc.dTargsBuf, sc.dFragsBuf)
							if len(sc.curBucketBuf) >= fragWriteBufSize {
								if err := flushCurBucket(); err != nil {
									stripeErr.CompareAndSwap(nil, err)
									return
								}
							}
						} else {
							// Full 65,536-leaf chunk at N_b: fuse Tier-0 into
							// chunk-relative (relDepth <= 16, relBits uint16)
							// coordinates and emit ONE compact Kind-1 record!
							sc.cTargsBuf = sc.cTargsBuf[:0]
							sc.cFragsBuf = sc.cFragsBuf[:0]
							ch.proveSubtree(tileRows, 0, delTileMask, &sc.cTargsBuf, &sc.cFragsBuf)

							var tileRelDepth [tileLeaves]uint8
							var tileRelBits [tileLeaves]uint16
							for _, t := range sc.cTargsBuf {
								tileRelDepth[t.localIdx] = t.relDepth
								tileRelBits[t.localIdx] = uint16(t.relBits)
							}

							sc.crTargsBuf = sc.crTargsBuf[:0]
							sc.crFragsBuf = sc.crFragsBuf[:0]
							for _, pf := range sc.cFragsBuf {
								sc.crFragsBuf = append(sc.crFragsBuf, bulkChunkRelFrag{
									relDepth: pf.relDepth,
									relBits:  uint16(pf.relBits),
									hash:     pf.hash,
								})
							}
							for k := ei; k < ej; k++ {
								if !chunkT1Events[k].hasDel {
									continue
								}
								lt := chunkT1Events[k].localTile
								d1 := tileRelDepth[lt]
								b1 := tileRelBits[lt]
								sp := sc.chunkTileProofs[chunkT1Events[k].tileDelRef]

								var leafDepth [tileLeaves]uint8
								var leafBits [tileLeaves]uint16
								for _, t := range sc.tpTargs[sp.targLo:sp.targHi] {
									leafDepth[t.localIdx] = d1 + t.relDepth
									leafBits[t.localIdx] = (b1 << t.relDepth) | uint16(t.relBits)
								}
								for _, pf := range sc.tpFrags[sp.fragLo:sp.fragHi] {
									sc.crFragsBuf = append(sc.crFragsBuf, bulkChunkRelFrag{
										relDepth: d1 + pf.relDepth,
										relBits:  (b1 << pf.relDepth) | uint16(pf.relBits),
										hash:     pf.hash,
									})
								}
								callers := sc.tpCallers[sp.callerLo:sp.callerHi]
								locals := sc.tpLocals[sp.callerLo:sp.callerHi]
								for di, caller := range callers {
									local := locals[di]
									sc.crTargsBuf = append(sc.crTargsBuf, bulkChunkRelTarg{
										callerIdx: caller,
										relDepth:  leafDepth[local],
										relBits:   leafBits[local],
									})
								}
							}
							sc.curBucketBuf = appendChunkRelFragRecord(sc.curBucketBuf, relInB, uint32(cid), sc.crTargsBuf, sc.crFragsBuf)
							if len(sc.curBucketBuf) >= fragWriteBufSize {
								if err := flushCurBucket(); err != nil {
									stripeErr.CompareAndSwap(nil, err)
									return
								}
							}
						}
					}

					// Apply all tile root updates in ONE dirty rehash pass.
					var dirty mask256
					for k := ei; k < ej; k++ {
						if chunkT1Events[k].hasUpdate {
							ch.setLeaf(chunkT1Events[k].localTile, chunkT1Events[k].newRoot)
							dirty.set(chunkT1Events[k].localTile)
						}
					}
					if !dirty.isEmpty() {
						ch.updateDirty(dirty)
					}

					if fullAfter {
						out.t2Events = append(out.t2Events, bulkT2Event{
							blk:       blk,
							chunkID:   cid,
							hasDel:    fullBefore && delTileCount > 0,
							hasUpdate: true,
							isAppend:  !fullBefore,
							newRoot:   ch.root(),
						})
					} else if cid == (nAfter>>chunkRows) && ((nAfter>>tileRows)&(tileLeaves-1)) != 0 {
						tailTiles := (nAfter >> tileRows) & (tileLeaves - 1)
						var tr tailRoots8
						for r := int(tileRows) - 1; r >= 0; r-- {
							if (tailTiles>>uint(r))&1 == 0 {
								continue
							}
							rootIdx := uint16((tailTiles >> uint(r)) &^ 1)
							tr.roots[tr.count] = ch.nodeHash(uint8(r), rootIdx)
							tr.count++
						}
						out.tail1Updates = append(out.tail1Updates, bulkTail1Update{
							blk:  blk,
							data: tr,
						})
					}

					ei = ej
				}

				if err := flushCurBucket(); err != nil {
					stripeErr.CompareAndSwap(nil, err)
					return
				}

				if !ch.isEmpty() {
					out.finalChunk = ch
					out.finalRoot = ch.root()
				}
			})

			if v := stripeErr.Load(); v != nil {
				pass2Err = v.(error)
				aborted.Store(true)
				break
			}

			// Verify 256-bit multiset delHash checksum across all chunks in this stripe!
			var gotSum delSum256
			for ci := range chunkOuts {
				gotSum.add(chunkOuts[ci].delSum)
			}
			if gotSum != st.delSum {
				pass2Err = fmt.Errorf("stripe %d 256-bit delHash verification checksum mismatch", st.idx)
				aborted.Store(true)
				break
			}

			// Collect final tiles/chunks and publish Tier-2/tail updates to Pass 3.
			if w.opts.GenerateRoots {
				pass3Mu.Lock()
			}
			for ci := range chunkOuts {
				co := &chunkOuts[ci]
				allFinalTiles = append(allFinalTiles, co.finalTiles...)
				allFinalChunks = append(allFinalChunks, bulkFinalChunk{
					chunkID: co.chunkID,
					ch:      co.finalChunk,
					root:    co.finalRoot,
				})
				if co.finalTail != nil {
					finalTailPtr = co.finalTail
				}
				if w.opts.GenerateRoots {
					for _, ev := range co.t2Events {
						bIdx := int(ev.blk) / K
						bucketT2[bIdx] = append(bucketT2[bIdx], ev)
					}
					for _, tu := range co.tail0Updates {
						bIdx := int(tu.blk) / K
						bucketTail0[bIdx] = append(bucketTail0[bIdx], tu)
					}
					for _, tu := range co.tail1Updates {
						bIdx := int(tu.blk) / K
						bucketTail1[bIdx] = append(bucketTail1[bIdx], tu)
					}
				}
			}
			if w.opts.GenerateRoots {
				if st.endChunk > 0 {
					cDone = st.endChunk - 1
					hasCDone = true
				}
				pass3Cond.Signal()
				pass3Mu.Unlock()
			}

			// Drop per-stripe slices immediately so GC reclaims them before next stripe.
			events = nil
			addHashes = nil
			tileSpans = nil
			chunkSpans = nil
			initTiles = nil
			chunkOuts = nil
		} else if w.opts.GenerateRoots {
			pass3Mu.Lock()
			if st.endChunk > 0 {
				cDone = st.endChunk - 1
				hasCDone = true
			}
			pass3Cond.Signal()
			pass3Mu.Unlock()
		}
	}
	workerScratch = nil

	// Signal Pass 3 that all stripes finished (or aborted) and wait for it.
	if w.opts.GenerateRoots {
		pass3Mu.Lock()
		pass2AllDone = true
		pass3Cond.Broadcast()
		pass3Mu.Unlock()
		pass3Wg.Wait()
	}

	// Seal/cleanup any remaining fragment files on error.
	if pass2Err != nil || pass3Err != nil {
		for _, fb := range fragBuckets {
			_, _ = fb.seal()
			_ = os.Remove(fb.path)
		}
		for _, st := range w.stripes {
			if st.path != "" {
				_ = os.Remove(st.path)
			}
		}
		// Atomicity on failure: Forest tiles/mid/top/numLeaves are completely
		// unchanged; roll back posIdx to exact pre-window committed state
		// unless a successor BulkSession currently owns posIdx (its Abort()
		// will run rebuildPosIndexLocked after releasing ownership).
		w.f.mu.Lock()
		if w.f.bulkPosOwner == nil {
			_ = w.f.rebuildPosIndexFromStateLocked()
		}
		w.f.mu.Unlock()
		if pass2Err != nil {
			return pass2Err
		}
		return pass3Err
	}

	// =========================================================================
	// FAST-FORWARD TIER-2 UPDATE (!GenerateRoots)
	// =========================================================================
	if !w.opts.GenerateRoots {
		// Update existing completed chunks, then append newly completed chunks
		// in strictly ascending chunkID order.
		finalFullChunks := winFinalNumLeaves >> chunkRows
		chunkRootMap := make(map[uint64]utreexo.Hash, len(allFinalChunks))
		for _, fc := range allFinalChunks {
			chunkRootMap[fc.chunkID] = fc.root
			if fc.chunkID < workTop.numChunks {
				workTop.updateChunk(fc.chunkID, fc.root)
			}
		}
		var tmpChunk subtree256
		for cid := workTop.numChunks; cid < finalFullChunks; cid++ {
			root, ok := chunkRootMap[cid]
			if !ok {
				hasChunk, err := w.f.mid.loadChunkInto(cid, &tmpChunk)
				if err != nil {
					return err
				}
				if hasChunk {
					root = tmpChunk.root()
				}
			}
			workTop.appendChunk(root)
		}
	}

	// =========================================================================
	// ATOMIC WINDOW COMMIT INTO FOREST
	// =========================================================================
	w.f.mu.Lock()
	if winFinalTailRem == 0 {
		w.f.tailTile.reset()
	} else if finalTailPtr != nil {
		w.f.tailTile = *finalTailPtr
	}

	w.f.tiles.cacheMu.Lock()
	for i := range allFinalTiles {
		ft := &allFinalTiles[i]
		w.f.tiles.putOwnedCacheLocked(ft.tileID, ft.mask, ft.hashes, ft.root)
		ft.hashes = nil
	}
	w.f.tiles.cacheMu.Unlock()
	allFinalTiles = nil

	for _, fc := range allFinalChunks {
		w.f.mid.putDirty(fc.chunkID, fc.ch)
	}

	w.f.top = workTop
	w.f.numLeaves = winFinalNumLeaves
	w.f.numBlocks += uint64(B)
	w.f.blockPrefix = append(w.f.blockPrefix, w.numLeavesAt[1:]...)

	if err := w.undoSpill.commitInto(w.f.undo); err != nil {
		w.f.mu.Unlock()
		return err
	}
	w.f.syncFlushPendingBytesLocked()
	var finalRoots []utreexo.Hash
	if !w.opts.GenerateRoots && onRange != nil {
		finalRoots = w.f.getRootsLocked()
	}
	w.f.mu.Unlock()

	committed = true

	// Fast-forward callback (only final block carries finalRoots).
	if !w.opts.GenerateRoots && onRange != nil {
		results := make([]BlockResult, B)
		for b := 0; b < B; b++ {
			results[b].NumLeaves = w.numLeavesAt[b+1]
		}
		results[B-1].Roots = finalRoots
		if err := onRange(0, B, results); err != nil {
			return err
		}
	}

	return nil
}

// runPass3Bucket advances workTop across [bLo .. bHi), reads and deletes
// blk_<bucketIdx>.frag, and stitches canonical BIP-0181 proofs in parallel.
func (w *BulkWindow) runPass3Bucket(
	bucketIdx, bLo, bHi int,
	workTop *topTree,
	curTail0 *tailRoots8,
	curTail1 *tailRoots8,
	t2Evs []bulkT2Event,
	t0Ups []bulkTail0Update,
	t1Ups []bulkTail1Update,
	fragBuckets []*fragBucketWriter,
	workers int,
) ([]BlockResult, error) {
	nBlks := bHi - bLo

	// Overlap sealing, reading, and unlinking blk_<bucketIdx>.frag concurrently
	// with the Tier-2 workTop loop below! All chunks needed for this bucket
	// have already finished Pass 2 by the Ascending-Chunk Watermark invariant.
	var fragData []byte
	var fragErr error
	var fragDone chan struct{}
	if w.opts.GenerateProofs {
		fragDone = make(chan struct{})
		fb := fragBuckets[bucketIdx]
		go func() {
			defer close(fragDone)
			hasData, err := fb.seal()
			if err != nil {
				fragErr = fmt.Errorf("seal frag bucket %d: %w", bucketIdx, err)
				return
			}
			if hasData {
				data, err := os.ReadFile(fb.path)
				_ = os.Remove(fb.path)
				if err != nil {
					fragErr = fmt.Errorf("read frag bucket %d: %w", bucketIdx, err)
					return
				}
				fragData = data
			}
		}()
	}

	// Group Tier-2 events by local block index (preserving strictly ascending
	// chunkID order since Pass 2 appended stripes in ascending chunkID order!).
	blockT2 := make([][]bulkT2Event, nBlks)
	for _, ev := range t2Evs {
		blockT2[int(ev.blk)-bLo] = append(blockT2[int(ev.blk)-bLo], ev)
	}

	tail0Set := make([]bool, nBlks)
	tail0Data := make([]tailRoots8, nBlks)
	for _, tu := range t0Ups {
		idx := int(tu.blk) - bLo
		tail0Set[idx] = true
		tail0Data[idx] = tu.data
	}
	tail1Set := make([]bool, nBlks)
	tail1Data := make([]tailRoots8, nBlks)
	for _, tu := range t1Ups {
		idx := int(tu.blk) - bLo
		tail1Set[idx] = true
		tail1Data[idx] = tu.data
	}

	blockRoots := make([][]utreexo.Hash, nBlks)
	var blockChunkPos [][]bulkChunkPosEntry
	var blockT2Frags [][]proofFragment
	if w.opts.GenerateProofs {
		blockChunkPos = make([][]bulkChunkPosEntry, nBlks)
		blockT2Frags = make([][]proofFragment, nBlks)
	}

	var sortedDelChunks []uint64
	var chunkPosBuf []uint64
	var t2DirtyCur, t2DirtyNext, t2HashParents []uint64

	for rel := 0; rel < nBlks; rel++ {
		b := bLo + rel
		nBefore := w.numLeavesAt[b]
		nAfter := w.numLeavesAt[b+1]
		evs := blockT2[rel]

		if len(evs) > 0 {
			if w.opts.GenerateProofs {
				sortedDelChunks = sortedDelChunks[:0]
				for _, ev := range evs {
					if ev.hasDel {
						sortedDelChunks = append(sortedDelChunks, ev.chunkID)
					}
				}
				if len(sortedDelChunks) > 0 {
					if cap(chunkPosBuf) < len(sortedDelChunks) {
						chunkPosBuf = make([]uint64, len(sortedDelChunks))
					} else {
						chunkPosBuf = chunkPosBuf[:len(sortedDelChunks)]
					}
					var frags []proofFragment
					workTop.proveChunks(nBefore, sortedDelChunks, chunkPosBuf, &frags)
					blockT2Frags[rel] = frags

					entries := make([]bulkChunkPosEntry, len(sortedDelChunks))
					for i, cid := range sortedDelChunks {
						entries[i] = bulkChunkPosEntry{chunkID: uint32(cid), cPos: chunkPosBuf[i]}
					}
					blockChunkPos[rel] = entries
				}
			}

			// Update existing chunks in one deduplicated SIMD-batched pass,
			// then append newly completed chunks in ascending chunkID order.
			workTop.updateChunksBatch(evs, &t2DirtyCur, &t2DirtyNext, &t2HashParents)
			for _, ev := range evs {
				if ev.isAppend {
					workTop.appendChunk(ev.newRoot)
				}
			}
		}

		// Stitch complete post-block Roots: Tier 2 + carried Tier 1 + carried Tier 0.
		if (nAfter & (tileLeaves - 1)) == 0 {
			curTail0.count = 0
		} else if tail0Set[rel] {
			*curTail0 = tail0Data[rel]
		}
		if ((nAfter >> tileRows) & (tileLeaves - 1)) == 0 {
			curTail1.count = 0
		} else if tail1Set[rel] {
			*curTail1 = tail1Data[rel]
		}

		roots := make([]utreexo.Hash, 0, bits.OnesCount64(nAfter))
		roots = workTop.appendRoots(roots)
		for i := uint8(0); i < curTail1.count; i++ {
			roots = append(roots, curTail1.roots[i])
		}
		for i := uint8(0); i < curTail0.count; i++ {
			roots = append(roots, curTail0.roots[i])
		}
		blockRoots[rel] = roots
	}

	results := make([]BlockResult, nBlks)
	if !w.opts.GenerateProofs {
		for rel := 0; rel < nBlks; rel++ {
			results[rel] = BlockResult{
				Roots:     blockRoots[rel],
				NumLeaves: w.numLeavesAt[bLo+rel+1],
			}
		}
		return results, nil
	}

	// Wait for concurrent blk_<bucketIdx>.frag read to finish.
	<-fragDone
	if fragErr != nil {
		return nil, fragErr
	}

	// Index record offsets per block in one linear pass (zero copy).
	blockRecOffs := make([][]int, nBlks)
	for off := 0; off < len(fragData); {
		kind := fragData[off]
		switch kind {
		case fragKindDirect:
			if off+11 > len(fragData) {
				return nil, fmt.Errorf("truncated kind-0 frag header in bucket %d", bucketIdx)
			}
			rel := int(binary.LittleEndian.Uint16(fragData[off+1 : off+3]))
			nTargs := int(binary.LittleEndian.Uint32(fragData[off+3 : off+7]))
			nFrags := int(binary.LittleEndian.Uint32(fragData[off+7 : off+11]))
			recSize := 11 + nTargs*12 + nFrags*40
			if off+recSize > len(fragData) {
				return nil, fmt.Errorf("truncated kind-0 frag payload in bucket %d", bucketIdx)
			}
			blockRecOffs[rel] = append(blockRecOffs[rel], off)
			off += recSize
		case fragKindChunkRel:
			if off+15 > len(fragData) {
				return nil, fmt.Errorf("truncated kind-1 frag header in bucket %d", bucketIdx)
			}
			rel := int(binary.LittleEndian.Uint16(fragData[off+1 : off+3]))
			nTargs := int(binary.LittleEndian.Uint32(fragData[off+7 : off+11]))
			nFrags := int(binary.LittleEndian.Uint32(fragData[off+11 : off+15]))
			recSize := 15 + nTargs*7 + nFrags*35
			if off+recSize > len(fragData) {
				return nil, fmt.Errorf("truncated kind-1 frag payload in bucket %d", bucketIdx)
			}
			blockRecOffs[rel] = append(blockRecOffs[rel], off)
			off += recSize
		default:
			return nil, fmt.Errorf("unknown frag record kind %d in bucket %d", kind, bucketIdx)
		}
	}

	// Parallel canonical BIP-0181 proof assembly across workers (independent of f.pool!).
	p3Workers := workers
	if nBlks < 32 {
		p3Workers = 1
	} else if p3Workers > nBlks {
		p3Workers = nBlks
	}
	var nextRel atomic.Int64
	var wg sync.WaitGroup
	wg.Add(p3Workers)
	for g := 0; g < p3Workers; g++ {
		go func() {
			defer wg.Done()
			p3s := pass3ScratchPool.Get().(*pass3AssemblyScratch)
			defer func() {
				if cap(p3s.frags) <= 131072 {
					p3s.frags = p3s.frags[:0]
				} else {
					p3s.frags = nil
				}
				if cap(p3s.order) <= 131072 {
					p3s.order = p3s.order[:0]
				} else {
					p3s.order = nil
				}
				pass3ScratchPool.Put(p3s)
			}()
			frags := p3s.frags
			order := p3s.order
			for {
				rel := int(nextRel.Add(1) - 1)
				if rel >= nBlks {
					p3s.frags = frags
					p3s.order = order
					return
				}
				b := bLo + rel
				nDels := int(w.delCounts[b])
				if nDels == 0 {
					results[rel] = BlockResult{
						Roots:     blockRoots[rel],
						NumLeaves: w.numLeavesAt[b+1],
					}
					continue
				}

				targets := make([]uint64, nDels)
				frags = frags[:0]
				frags = append(frags, blockT2Frags[rel]...)

				cEntries := blockChunkPos[rel]
				for _, recOff := range blockRecOffs[rel] {
					kind := fragData[recOff]
					if kind == fragKindDirect {
						nTargs := int(binary.LittleEndian.Uint32(fragData[recOff+3 : recOff+7]))
						nFrags := int(binary.LittleEndian.Uint32(fragData[recOff+7 : recOff+11]))
						p := recOff + 11
						for i := 0; i < nTargs; i++ {
							caller := binary.LittleEndian.Uint32(fragData[p : p+4])
							targets[caller] = binary.LittleEndian.Uint64(fragData[p+4 : p+12])
							p += 12
						}
						for i := 0; i < nFrags; i++ {
							var pf proofFragment
							pf.pos = binary.LittleEndian.Uint64(fragData[p : p+8])
							copy(pf.hash[:], fragData[p+8:p+40])
							frags = append(frags, pf)
							p += 40
						}
					} else {
						cid := binary.LittleEndian.Uint32(fragData[recOff+3 : recOff+7])
						nTargs := int(binary.LittleEndian.Uint32(fragData[recOff+7 : recOff+11]))
						nFrags := int(binary.LittleEndian.Uint32(fragData[recOff+11 : recOff+15]))
						cPos := lookupChunkPos(cEntries, cid)
						p := recOff + 15
						for i := 0; i < nTargs; i++ {
							caller := binary.LittleEndian.Uint32(fragData[p : p+4])
							d := fragData[p+4]
							bits16 := binary.LittleEndian.Uint16(fragData[p+5 : p+7])
							targets[caller] = (cPos << d) | uint64(bits16)
							p += 7
						}
						for i := 0; i < nFrags; i++ {
							var pf proofFragment
							d := fragData[p]
							bits16 := binary.LittleEndian.Uint16(fragData[p+1 : p+3])
							pf.pos = (cPos << d) | uint64(bits16)
							copy(pf.hash[:], fragData[p+3:p+35])
							frags = append(frags, pf)
							p += 35
						}
					}
				}

				var proofHashes []utreexo.Hash
				if len(frags) > 0 {
					if cap(order) < len(frags) {
						order = make([]fragOrder, len(frags))
					} else {
						order = order[:len(frags)]
					}
					for i, pf := range frags {
						order[i] = fragOrder{pos: pf.pos, idx: uint32(i)}
					}
					sortFragOrder(order)
					proofHashes = make([]utreexo.Hash, len(frags))
					for i, o := range order {
						proofHashes[i] = frags[o.idx].hash
					}
				}

				results[rel] = BlockResult{
					Proof: utreexo.Proof{
						Targets: targets,
						Proof:   proofHashes,
					},
					Roots:     blockRoots[rel],
					NumLeaves: w.numLeavesAt[b+1],
				}
			}
		}()
	}
	wg.Wait()
	return results, nil
}

func lookupChunkPos(entries []bulkChunkPosEntry, cid uint32) uint64 {
	if len(entries) <= 8 {
		for _, e := range entries {
			if e.chunkID == cid {
				return e.cPos
			}
		}
		return 0
	}
	i := sort.Search(len(entries), func(i int) bool {
		return entries[i].chunkID >= cid
	})
	if i < len(entries) && entries[i].chunkID == cid {
		return entries[i].cPos
	}
	return 0
}

// sortFragOrder sorts fragOrder entries by ascending pos without generic
// comparator indirection overhead.
func sortFragOrder(a []fragOrder) {
	if len(a) <= 24 {
		for i := 1; i < len(a); i++ {
			v := a[i]
			j := i - 1
			for j >= 0 && a[j].pos > v.pos {
				a[j+1] = a[j]
				j--
			}
			a[j+1] = v
		}
		return
	}
	// Iterative quicksort with median-of-3 pivot and insertion cutoff.
	type span struct{ lo, hi int }
	var stack [64]span
	sp := 0
	lo, hi := 0, len(a)-1
	for {
		for hi-lo > 24 {
			mid := lo + (hi-lo)>>1
			if a[mid].pos < a[lo].pos {
				a[lo], a[mid] = a[mid], a[lo]
			}
			if a[hi].pos < a[lo].pos {
				a[lo], a[hi] = a[hi], a[lo]
			}
			if a[hi].pos < a[mid].pos {
				a[mid], a[hi] = a[hi], a[mid]
			}
			pivot := a[mid].pos
			i, j := lo, hi
			for {
				for a[i].pos < pivot {
					i++
				}
				for a[j].pos > pivot {
					j--
				}
				if i >= j {
					break
				}
				a[i], a[j] = a[j], a[i]
				i++
				j--
			}
			if j-lo < hi-j {
				stack[sp] = span{j + 1, hi}
				sp++
				hi = j
			} else {
				stack[sp] = span{lo, j}
				sp++
				lo = j + 1
			}
		}
		for i := lo + 1; i <= hi; i++ {
			v := a[i]
			j := i - 1
			for j >= lo && a[j].pos > v.pos {
				a[j+1] = a[j]
				j--
			}
			a[j+1] = v
		}
		if sp == 0 {
			return
		}
		sp--
		lo, hi = stack[sp].lo, stack[sp].hi
	}
}

func sortBulkEventsByKey(a []bulkStripeEvent) {
	if len(a) <= 24 {
		for i := 1; i < len(a); i++ {
			v := a[i]
			j := i - 1
			for j >= 0 && a[j].key > v.key {
				a[j+1] = a[j]
				j--
			}
			a[j+1] = v
		}
		return
	}
	type span struct{ lo, hi int }
	var stack [64]span
	sp := 0
	lo, hi := 0, len(a)-1
	for {
		for hi-lo > 24 {
			mid := lo + (hi-lo)>>1
			if a[mid].key < a[lo].key {
				a[lo], a[mid] = a[mid], a[lo]
			}
			if a[hi].key < a[lo].key {
				a[lo], a[hi] = a[hi], a[lo]
			}
			if a[hi].key < a[mid].key {
				a[mid], a[hi] = a[hi], a[mid]
			}
			pivot := a[mid].key
			i, j := lo, hi
			for {
				for a[i].key < pivot {
					i++
				}
				for a[j].key > pivot {
					j--
				}
				if i >= j {
					break
				}
				a[i], a[j] = a[j], a[i]
				i++
				j--
			}
			if j-lo < hi-j {
				stack[sp] = span{j + 1, hi}
				sp++
				hi = j
			} else {
				stack[sp] = span{lo, j}
				sp++
				lo = j + 1
			}
		}
		for i := lo + 1; i <= hi; i++ {
			v := a[i]
			j := i - 1
			for j >= lo && a[j].key > v.key {
				a[j+1] = a[j]
				j--
			}
			a[j+1] = v
		}
		if sp == 0 {
			return
		}
		sp--
		lo, hi = stack[sp].lo, stack[sp].hi
	}
}

func sortBulkStripeEventsParallel(pool *workerPool, events []bulkStripeEvent) []bulkStripeEvent {
	n := len(events)
	if n < 4096 || pool == nil || pool.workers <= 1 {
		sortBulkEventsByKey(events)
		return events
	}

	k := pool.workers * 8
	if k < 32 {
		k = 32
	} else if k > 256 {
		k = 256
	}

	const oversample = 16
	sampleN := k * oversample
	samples := make([]uint32, sampleN)
	for i := 0; i < sampleN; i++ {
		idx := int(uint64(i) * uint64(n-1) / uint64(sampleN-1))
		samples[i] = events[idx].relTile()
	}
	slices.Sort(samples)

	var splitBuf [255]uint32
	splitters := splitBuf[:0]
	for b := 1; b < k; b++ {
		v := samples[b*oversample]
		if len(splitters) == 0 || v > splitters[len(splitters)-1] {
			splitters = append(splitters, v)
		}
	}
	numBuckets := len(splitters) + 1
	if numBuckets <= 1 {
		sortBulkEventsByKey(events)
		return events
	}

	pCount := pool.workers
	bucketIDs := make([]uint8, n)
	counts := make([]int, pCount*numBuckets)

	pool.parallelFor(pCount, 1, func(_ int, p int) {
		lo := p * n / pCount
		hi := (p + 1) * n / pCount
		localCounts := counts[p*numBuckets : (p+1)*numBuckets]
		nSplit := len(splitters)
		for i := lo; i < hi; i++ {
			rt := events[i].relTile()
			l, r := 0, nSplit
			for l < r {
				mid := int(uint(l+r) >> 1)
				if rt < splitters[mid] {
					r = mid
				} else {
					l = mid + 1
				}
			}
			bucketIDs[i] = uint8(l)
			localCounts[l]++
		}
	})

	bucketOffsets := make([]int, numBuckets+1)
	writePos := make([]int, pCount*numBuckets)
	pos := 0
	for b := 0; b < numBuckets; b++ {
		bucketOffsets[b] = pos
		for p := 0; p < pCount; p++ {
			writePos[p*numBuckets+b] = pos
			pos += counts[p*numBuckets+b]
		}
	}
	bucketOffsets[numBuckets] = pos

	sorted := make([]bulkStripeEvent, n)
	pool.parallelFor(pCount, 1, func(_ int, p int) {
		lo := p * n / pCount
		hi := (p + 1) * n / pCount
		wp := writePos[p*numBuckets : (p+1)*numBuckets]
		for i := lo; i < hi; i++ {
			b := bucketIDs[i]
			dst := wp[b]
			sorted[dst] = events[i]
			wp[b] = dst + 1
		}
	})
	bucketIDs = nil

	// Sort each bucket in parallel: when the bucket's tile span fits in L1 cache
	// (< 4096 tiles), use an O(N) counting sort by relTile into events[lo:hi]
	// (zero extra allocation!) followed by fast per-tile key sort.
	pool.parallelFor(numBuckets, 1, func(_ int, b int) {
		lo := bucketOffsets[b]
		hi := bucketOffsets[b+1]
		m := hi - lo
		if m <= 1 {
			return
		}
		if m <= 64 {
			sortBulkEventsByKey(sorted[lo:hi])
			return
		}

		bucket := sorted[lo:hi]
		minT := bucket[0].relTile()
		maxT := minT
		for i := 1; i < m; i++ {
			rt := bucket[i].relTile()
			if rt < minT {
				minT = rt
			} else if rt > maxT {
				maxT = rt
			}
		}
		span := int(maxT-minT) + 1
		if span == 1 {
			sortBulkEventsByKey(bucket)
			return
		}
		if span <= 4096 {
			var tCounts [4096]int32
			for i := 0; i < m; i++ {
				tCounts[bucket[i].relTile()-minT]++
			}
			var tOffs [4097]int32
			var acc int32
			for t := 0; t < span; t++ {
				tOffs[t] = acc
				acc += tCounts[t]
			}
			tOffs[span] = acc

			scratch := events[lo:hi]
			var curs [4096]int32
			copy(curs[:span], tOffs[:span])
			for i := 0; i < m; i++ {
				idx := bucket[i].relTile() - minT
				dst := curs[idx]
				scratch[dst] = bucket[i]
				curs[idx] = dst + 1
			}
			for t := 0; t < span; t++ {
				tLo := tOffs[t]
				tHi := tOffs[t+1]
				if tHi-tLo > 1 {
					sortBulkEventsByKey(scratch[tLo:tHi])
				}
			}
			copy(bucket, scratch)
			return
		}
		sortBulkEventsByKey(bucket)
	})

	return sorted
}
