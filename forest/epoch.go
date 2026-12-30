package forest

import (
	"fmt"
	"math/bits"
	"slices"
	"sync/atomic"

	"github.com/utreexo/utreexo"
)

// BlockInput specifies one block's additions and deletions for ApplyBatch.
type BlockInput struct {
	Adds      []utreexo.Leaf
	DelHashes []utreexo.Hash
}

// BlockResult carries the canonical post-block state and pre-block deletion proof
// for one block processed by ApplyBatch.
type BlockResult struct {
	Proof      utreexo.Proof // canonical BIP-0181 proof (empty when GenerateProofs == false)
	Roots      []utreexo.Hash
	NumLeaves  uint64
	AddIndexes []int32 // creation-block addIndex for each DelHash (in caller DelHashes order)
}

// BatchOptions controls ApplyBatch execution.
type BatchOptions struct {
	// GenerateProofs produces canonical BIP-0181 proofs and post-block Roots for
	// every block in the epoch, bit-for-bit identical to sequential Prove + Modify.
	// When false (fast-forward mode), intermediate per-block hashing and proofs
	// are skipped and dirty tiles/chunks/top-tree are recomputed once at epoch end.
	GenerateProofs bool

	// OnBlock, if non-nil, streams each block's BlockResult in ascending block
	// order (0..len(blocks)-1) as Stage 4 assembles it. When OnBlock is set,
	// ApplyBatch returns (nil, err) rather than retaining all results in RAM.
	OnBlock func(blockIdx int, res *BlockResult) error
}

// ApplyBatch applies a contiguous epoch of blocks [0..len(blocks)-1] atomically
// using the 4-stage fork-join parallel epoch engine:
//   - Stage 1: Atomic pre-validation, 256-sharded parallel position resolution,
//     and intra-epoch posindex bypass.
//   - Stage 2: Parallel Tier-0 tile replay (including partial tail tiles & full
//     32-byte verification before any Forest mutation).
//   - Stage 3: Parallel Tier-1 mid-chunk replay (including partial tail chunks).
//   - Stage 4: Tier-2 Top-Tree replay, 3-tier root stitching, and parallel
//     row-63-sorted canonical proof assembly.
//
// If any block contains an invalid, missing, empty, or double-spent deletion,
// ApplyBatch returns an error and leaves the Forest completely unchanged.
func (f *Forest) ApplyBatch(blocks []BlockInput, opts BatchOptions) ([]BlockResult, error) {
	if len(blocks) == 0 {
		return nil, nil
	}

	f.mu.Lock()
	defer f.mu.Unlock()

	return f.applyBatchLocked(blocks, opts)
}

type shardOp struct {
	hash    utreexo.Hash
	leafPos uint64 // for ADD: assigned leafPos; for DEL: unused
	opIndex uint32 // for ADD: addIndex in block; for DEL: global del index
	isAdd   bool
}

type shardPreDel struct {
	hash    utreexo.Hash
	leafPos uint64
}

type shardSurvAdd struct {
	hash   utreexo.Hash
	packed uint64
}

type tileEventKind uint8

const (
	evDel tileEventKind = iota
	evAdd
	evTailTouch // block has >=1 add (possibly all empty) spanning this tile
)

// tileEvent is a compact 24-byte event referencing hashes directly in blocks[blk]
// so Stage 2 event scattering and sorting never copy 32-byte hashes.
type tileEvent struct {
	tileID      uint64
	blk         uint32
	opIdx       uint32 // index into blocks[blk].DelHashes (evDel) or blocks[blk].Adds (evAdd)
	localLeaf   uint8
	kind        tileEventKind
	needsVerify bool
}

type tier1Event struct {
	chunkID    uint64
	blk        uint32
	localTile  uint8
	hasDel     bool
	hasUpdate  bool
	isComplete bool
	newRoot    utreexo.Hash
	tileDelRef int32 // index into per-block tileProofOut list (-1 if !hasDel)
}

type tier2Event struct {
	blk         uint32
	chunkID     uint64
	hasDel      bool
	hasUpdate   bool
	isAppend    bool
	newRoot     utreexo.Hash
	chunkDelRef int32 // index into per-block chunkProofOut list (-1 if !hasDel)
}

type epochTileProofOut struct {
	blk        uint32
	tileID     uint64
	delCallers []uint32
	delLocals  []uint8
	localTargs []localTarget
	localFrags []localProofFrag
}

type epochChunkProofOut struct {
	blk        uint32
	chunkID    uint64
	tileRefs   []int32 // indices into blockTileOuts[blk]
	tileLocals []uint8
	localTargs []localTarget
	localFrags []localProofFrag
}

type tailRoots8 struct {
	count uint8
	roots [tileRows]utreexo.Hash
}

type fragOrder struct {
	pos uint64
	idx uint32
}

func cmpTileEvent(a, b tileEvent) int {
	if a.tileID != b.tileID {
		if a.tileID < b.tileID {
			return -1
		}
		return 1
	}
	if a.blk != b.blk {
		if a.blk < b.blk {
			return -1
		}
		return 1
	}
	if a.kind != b.kind {
		if a.kind < b.kind {
			return -1
		}
		return 1
	}
	if a.localLeaf < b.localLeaf {
		return -1
	}
	if a.localLeaf > b.localLeaf {
		return 1
	}
	return 0
}

func cmpTier1Event(a, b tier1Event) int {
	if a.chunkID != b.chunkID {
		if a.chunkID < b.chunkID {
			return -1
		}
		return 1
	}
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
}

// sortTileEventsParallel performs an order-preserving parallel sample sort of
// tileEvents on tileID, then sorts each bucket in parallel by
// (tileID, blk, kind, localLeaf). Using quantile splitters avoids skew when
// most events cluster near the rightmost tail tiles, while guaranteeing strictly
// ascending tileID order and keeping all events of the same tileID together so
// evDel < evAdd < evTailTouch is preserved for every (tileID, blk).
func sortTileEventsParallel(pool *workerPool, events []tileEvent) []tileEvent {
	n := len(events)
	if n < 4096 || pool == nil || pool.workers <= 1 {
		slices.SortFunc(events, cmpTileEvent)
		return events
	}

	k := pool.workers * 8
	if k < 32 {
		k = 32
	} else if k > 256 {
		k = 256
	}

	// Deterministic strided quantile sample of tileIDs.
	const oversample = 16
	sampleN := k * oversample
	samples := make([]uint64, sampleN)
	for i := 0; i < sampleN; i++ {
		idx := int(uint64(i) * uint64(n-1) / uint64(sampleN-1))
		samples[i] = events[idx].tileID
	}
	slices.Sort(samples)

	var splitBuf [255]uint64
	splitters := splitBuf[:0]
	for b := 1; b < k; b++ {
		v := samples[b*oversample]
		if len(splitters) == 0 || v > splitters[len(splitters)-1] {
			splitters = append(splitters, v)
		}
	}
	numBuckets := len(splitters) + 1
	if numBuckets <= 1 {
		slices.SortFunc(events, cmpTileEvent)
		return events
	}

	pCount := pool.workers
	bucketIDs := make([]uint8, n)
	counts := make([]int, pCount*numBuckets)

	// Pass 1: parallel bucket assignment & per-partition histograms.
	pool.parallelFor(pCount, 1, func(_ int, p int) {
		lo := p * n / pCount
		hi := (p + 1) * n / pCount
		localCounts := counts[p*numBuckets : (p+1)*numBuckets]
		nSplit := len(splitters)
		for i := lo; i < hi; i++ {
			tid := events[i].tileID
			l, r := 0, nSplit
			for l < r {
				mid := int(uint(l+r) >> 1)
				if tid < splitters[mid] {
					r = mid
				} else {
					l = mid + 1
				}
			}
			bucketIDs[i] = uint8(l)
			localCounts[l]++
		}
	})

	// Prefix sums for global bucket bounds and per-partition write cursors.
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

	// Pass 2: parallel scatter into order-preserving tileID buckets.
	sorted := make([]tileEvent, n)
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

	// Pass 3: parallel sort of each bucket by (tileID, blk, kind, localLeaf).
	pool.parallelFor(numBuckets, 1, func(_ int, b int) {
		lo := bucketOffsets[b]
		hi := bucketOffsets[b+1]
		if hi-lo > 1 {
			slices.SortFunc(sorted[lo:hi], cmpTileEvent)
		}
	})

	return sorted
}

// sortTier1EventsParallel performs an order-preserving parallel sample sort of
// Tier-1 events by (chunkID, blk, localTile).
func sortTier1EventsParallel(pool *workerPool, events []tier1Event) []tier1Event {
	n := len(events)
	if n < 4096 || pool == nil || pool.workers <= 1 {
		slices.SortFunc(events, cmpTier1Event)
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
	samples := make([]tier1Event, sampleN)
	for i := 0; i < sampleN; i++ {
		idx := int(uint64(i) * uint64(n-1) / uint64(sampleN-1))
		samples[i] = events[idx]
	}
	slices.SortFunc(samples, cmpTier1Event)

	splitters := make([]tier1Event, 0, k-1)
	for b := 1; b < k; b++ {
		v := samples[b*oversample]
		if len(splitters) == 0 || cmpTier1Event(v, splitters[len(splitters)-1]) > 0 {
			splitters = append(splitters, v)
		}
	}
	numBuckets := len(splitters) + 1
	if numBuckets <= 1 {
		slices.SortFunc(events, cmpTier1Event)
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
			ev := events[i]
			l, r := 0, nSplit
			for l < r {
				mid := int(uint(l+r) >> 1)
				if cmpTier1Event(ev, splitters[mid]) < 0 {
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

	sorted := make([]tier1Event, n)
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

	pool.parallelFor(numBuckets, 1, func(_ int, b int) {
		lo := bucketOffsets[b]
		hi := bucketOffsets[b+1]
		if hi-lo > 1 {
			slices.SortFunc(sorted[lo:hi], cmpTier1Event)
		}
	})

	return sorted
}

func (f *Forest) applyBatchLocked(blocks []BlockInput, opts BatchOptions) ([]BlockResult, error) {
	defer f.syncFlushPendingBytesLocked()
	B := len(blocks)

	// Compute per-block N_b prefix sums and global del offsets; validate bounds upfront.
	numLeavesAt := make([]uint64, B+1)
	delOffsets := make([]uint32, B+1)
	numLeavesAt[0] = f.numLeaves
	var totalAdds uint64
	var totalDels uint64

	for b := 0; b < B; b++ {
		nAdds := len(blocks[b].Adds)
		if nAdds > maxAddIndex {
			return nil, fmt.Errorf("block %d: %d adds exceeds max %d", b, nAdds, maxAddIndex)
		}
		numLeavesAt[b+1] = numLeavesAt[b] + uint64(nAdds)
		totalAdds += uint64(nAdds)
		delOffsets[b+1] = delOffsets[b] + uint32(len(blocks[b].DelHashes))
		totalDels += uint64(len(blocks[b].DelHashes))
	}
	if numLeavesAt[B] > posMask {
		return nil, fmt.Errorf("numLeaves overflow: %d exceeds 44-bit limit", numLeavesAt[B])
	}

	// =========================================================================
	// STAGE 1: Parallel 256-Sharded Position Resolution & Atomic Pre-Validation
	// =========================================================================

	// First check for empty delHashes and count ops per shard for flat allocation.
	var shardCounts [posShardCount]int
	for b := 0; b < B; b++ {
		for j, h := range blocks[b].DelHashes {
			if h == emptyHash {
				return nil, fmt.Errorf("block %d: empty delHash at index %d", b, j)
			}
			shardCounts[h[0]]++
		}
		for _, leaf := range blocks[b].Adds {
			if leaf.Hash != emptyHash {
				shardCounts[leaf.Hash[0]]++
			}
		}
	}

	// Single flat backing slice partitioned across 256 shards (zero per-shard heap churn).
	totalShardOps := 0
	var shardStarts [posShardCount + 1]int
	for s := 0; s < posShardCount; s++ {
		shardStarts[s] = totalShardOps
		totalShardOps += shardCounts[s]
	}
	shardStarts[posShardCount] = totalShardOps
	allShardOps := make([]shardOp, totalShardOps)
	var shardCursors [posShardCount]int
	copy(shardCursors[:], shardStarts[:posShardCount])

	// Scatter DELs before ADDs for every block b = 0..B-1 so each shard sees
	// exact chronological order for every hash sharing hash[0].
	for b := 0; b < B; b++ {
		delBase := delOffsets[b]
		for j, h := range blocks[b].DelHashes {
			s := h[0]
			pos := shardCursors[s]
			allShardOps[pos] = shardOp{
				hash:    h,
				opIndex: delBase + uint32(j),
				isAdd:   false,
			}
			shardCursors[s] = pos + 1
		}
		addBase := numLeavesAt[b]
		for i, leaf := range blocks[b].Adds {
			if leaf.Hash == emptyHash {
				continue
			}
			s := leaf.Hash[0]
			pos := shardCursors[s]
			allShardOps[pos] = shardOp{
				hash:    leaf.Hash,
				leafPos: addBase + uint64(i),
				opIndex: uint32(i),
				isAdd:   true,
			}
			shardCursors[s] = pos + 1
		}
	}

	delLeafPos := make([]uint64, totalDels)
	delAddIndex := make([]int32, totalDels)
	delNeedsVerify := make([]bool, totalDels)
	delFromEpoch := make([]bool, totalDels)

	var shardPreDels [posShardCount][]shardPreDel
	var shardSurvAdds [posShardCount][]shardSurvAdd
	var stage1Err atomic.Value

	f.pool.parallelFor(posShardCount, 4, func(_ int, s int) {
		ops := allShardOps[shardStarts[s]:shardStarts[s+1]]
		if len(ops) == 0 {
			return
		}
		sh := &f.posIdx.shards[s]

		// Reuse per-shard scratch maps across epochs; clear on entry and defer
		// so error returns never leave stale keys behind.
		localLive := f.stage1Live[s]
		if localLive == nil {
			localLive = make(map[utreexo.Hash]uint64, len(ops)/2+1)
			f.stage1Live[s] = localLive
		} else {
			clear(localLive)
		}
		defer clear(localLive)

		localDead := f.stage1Dead[s]
		if localDead == nil {
			localDead = make(map[utreexo.Hash]struct{}, len(ops)/2+1)
			f.stage1Dead[s] = localDead
		} else {
			clear(localDead)
		}
		defer clear(localDead)

		var preDels []shardPreDel

		for _, op := range ops {
			if stage1Err.Load() != nil {
				return
			}
			if !op.isAdd {
				// DEL
				if packed, ok := localLive[op.hash]; ok {
					// Born and spent inside this epoch -> posindex bypass!
					delete(localLive, op.hash)
					localDead[op.hash] = struct{}{}
					delLeafPos[op.opIndex] = unpackLeafPos(packed)
					delAddIndex[op.opIndex] = unpackAddIndex(packed)
					delNeedsVerify[op.opIndex] = false
					delFromEpoch[op.opIndex] = true
					continue
				}
				if _, dead := localDead[op.hash]; dead {
					stage1Err.CompareAndSwap(nil, fmt.Errorf("double spend of hash %x in epoch", op.hash[:8]))
					return
				}
				packed, needsVerify, found := sh.get(op.hash)
				if !found {
					stage1Err.CompareAndSwap(nil, fmt.Errorf("delHash %x not found in forest", op.hash[:8]))
					return
				}
				lp := unpackLeafPos(packed)
				delLeafPos[op.opIndex] = lp
				delAddIndex[op.opIndex] = unpackAddIndex(packed)
				delNeedsVerify[op.opIndex] = needsVerify
				delFromEpoch[op.opIndex] = false
				localDead[op.hash] = struct{}{}
				preDels = append(preDels, shardPreDel{hash: op.hash, leafPos: lp})
			} else {
				// ADD
				packed := packPosAddIndex(op.leafPos, int32(op.opIndex))
				localLive[op.hash] = packed
				delete(localDead, op.hash)
			}
		}

		shardPreDels[s] = preDels
		if len(localLive) > 0 {
			surv := make([]shardSurvAdd, 0, len(localLive))
			for h, packed := range localLive {
				surv = append(surv, shardSurvAdd{hash: h, packed: packed})
			}
			shardSurvAdds[s] = surv
		}
	})

	if v := stage1Err.Load(); v != nil {
		return nil, v.(error)
	}

	// =========================================================================
	// STAGE 2: Build Per-Tile Events & Parallel Tier-0 Tile Replay
	// =========================================================================
	// Estimate event capacity: totalDels + totalAdds + spanned tiles.
	eventsCap := int(totalDels) + int(totalAdds) + B*2
	tileEvents := make([]tileEvent, 0, eventsCap)

	for b := 0; b < B; b++ {
		ub := uint32(b)
		delBase := delOffsets[b]
		for j := range blocks[b].DelHashes {
			gIdx := delBase + uint32(j)
			lp := delLeafPos[gIdx]
			tileEvents = append(tileEvents, tileEvent{
				tileID:      lp >> tileRows,
				blk:         ub,
				opIdx:       uint32(j),
				localLeaf:   uint8(lp & (tileLeaves - 1)),
				kind:        evDel,
				needsVerify: delNeedsVerify[gIdx],
			})
		}

		nAdds := len(blocks[b].Adds)
		if nAdds > 0 {
			startLeaf := numLeavesAt[b]
			endLeaf := numLeavesAt[b+1]
			startTile := startLeaf >> tileRows
			endTile := (endLeaf - 1) >> tileRows
			// Emit evTailTouch for every tile spanned by this block's adds so even
			// all-empty-leaf blocks properly emit tile completions and tail0Roots.
			for tid := startTile; tid <= endTile; tid++ {
				tileEvents = append(tileEvents, tileEvent{
					tileID: tid,
					blk:    ub,
					kind:   evTailTouch,
				})
			}
			for i, leaf := range blocks[b].Adds {
				if leaf.Hash == emptyHash {
					continue
				}
				lp := startLeaf + uint64(i)
				tileEvents = append(tileEvents, tileEvent{
					tileID:    lp >> tileRows,
					blk:       ub,
					opIdx:     uint32(i),
					localLeaf: uint8(lp & (tileLeaves - 1)),
					kind:      evAdd,
				})
			}
		}
	}

	// Sort all tile events by (tileID, blk, kind, localLeaf) in parallel so each
	// tile's worker replays blocks strictly in ascending order with evDel before evAdd.
	tileEvents = sortTileEventsParallel(f.pool, tileEvents)

	// Partition sorted tileEvents into per-tile spans.
	type tileSpan struct {
		tileID uint64
		lo     int
		hi     int
	}
	tileSpans := make([]tileSpan, 0, len(tileEvents)/4+1)
	for i := 0; i < len(tileEvents); {
		tid := tileEvents[i].tileID
		j := i + 1
		for j < len(tileEvents) && tileEvents[j].tileID == tid {
			j++
		}
		tileSpans = append(tileSpans, tileSpan{tileID: tid, lo: i, hi: j})
		i = j
	}

	numTouchedTiles := len(tileSpans)
	initTailTileID := numLeavesAt[0] >> tileRows
	finalTailTileID := numLeavesAt[B] >> tileRows
	finalTailRem := numLeavesAt[B] & (tileLeaves - 1)

	// Per-tile worker outputs (no locking: each tile writes only to its own index).
	type directTargetOut struct {
		blk       uint32
		delCaller uint32
		pos63     uint64
	}
	type directFragOut struct {
		blk  uint32
		frag proofFragment
	}
	type tail0UpdateOut struct {
		blk  uint32
		data tailRoots8
	}
	type tileWorkerResult struct {
		tileID       uint64
		finalMask    mask256
		finalHashes  []utreexo.Hash
		finalRoot    utreexo.Hash
		finalTail    *subtree256
		t1Events     []tier1Event
		tileProofs   []epochTileProofOut
		directTargs  []directTargetOut
		directFrags  []directFragOut
		tail0Updates []tail0UpdateOut
	}

	tileResults := make([]tileWorkerResult, numTouchedTiles)

	// Coalesced elevator-sorted disk prefetch of all touched pre-epoch full tiles!
	initTiles := make([]compactTile, numTouchedTiles)
	if initTailTileID > 0 && numTouchedTiles > 0 {
		prefetchIDs := make([]uint64, numTouchedTiles)
		for idx, sp := range tileSpans {
			prefetchIDs[idx] = sp.tileID
		}
		if err := f.tiles.prefetchBatch(prefetchIDs, initTailTileID, &f.mid, initTiles); err != nil {
			return nil, fmt.Errorf("stage 2 prefetch: %w", err)
		}
	}

	var stage2Err atomic.Value

	// Reuse one scratch subtree256 per worker across epochs so Stage 2 runs with minimal allocs.
	numWorkers := f.opts.workers
	if numWorkers < 1 {
		numWorkers = 1
	}
	if len(f.stage2Tiles) < numWorkers {
		f.stage2Tiles = make([]subtree256, numWorkers)
	}
	workerTiles := f.stage2Tiles[:numWorkers]

	f.pool.parallelFor(numTouchedTiles, 8, func(wid int, idx int) {
		if stage2Err.Load() != nil {
			return
		}
		sp := tileSpans[idx]
		tid := sp.tileID
		evs := tileEvents[sp.lo:sp.hi]
		res := &tileResults[idx]
		res.tileID = tid

		tile := &workerTiles[wid]
		// Initialize tile from pre-epoch state (read-only on f.tailTile / initTiles).
		if tid < initTailTileID {
			ct := initTiles[idx]
			if ct.mask.isEmpty() {
				tile.reset()
			} else {
				tile.loadCompact(ct.mask, ct.hashes)
			}
		} else if tid == initTailTileID && (numLeavesAt[0]&(tileLeaves-1)) != 0 {
			*tile = f.tailTile
		} else {
			tile.reset()
		}

		if !opts.GenerateProofs {
			// Fast-forward mode: verify pre-epoch dels against initial tile, then apply
			// all epoch dels & adds in order and rebuild ONCE at epoch end!
			for _, ev := range evs {
				if ev.kind == evDel && ev.needsVerify {
					delH := blocks[ev.blk].DelHashes[ev.opIdx]
					if tile.leafHash(ev.localLeaf) != delH {
						stage2Err.CompareAndSwap(nil, fmt.Errorf("block %d: delHash %x not found in forest",
							ev.blk, delH[:8]))
						return
					}
				}
			}
			for _, ev := range evs {
				switch ev.kind {
				case evDel:
					tile.setLeaf(ev.localLeaf, emptyHash)
				case evAdd:
					tile.setLeaf(ev.localLeaf, blocks[ev.blk].Adds[ev.opIdx].Hash)
				}
			}
			tile.rebuildAll()
		} else {
			// Full proof mode: replay blocks touching tile tid strictly in ascending block order.
			var localTargsBuf []localTarget
			var localFragsBuf []localProofFrag

			for ei := 0; ei < len(evs); {
				blk := evs[ei].blk
				ej := ei + 1
				for ej < len(evs) && evs[ej].blk == blk {
					ej++
				}

				nBefore := numLeavesAt[blk]
				nAfter := numLeavesAt[blk+1]
				fullBefore := tid < (nBefore >> tileRows)
				fullAfter := tid < (nAfter >> tileRows)

				// 1. Collect and verify deletions for this block BEFORE mutating tile.
				var delMask mask256
				delCount := 0
				for k := ei; k < ej; k++ {
					if evs[k].kind != evDel {
						break // evDel sorts before evAdd/evTailTouch
					}
					if evs[k].needsVerify {
						delH := blocks[blk].DelHashes[evs[k].opIdx]
						if tile.leafHash(evs[k].localLeaf) != delH {
							stage2Err.CompareAndSwap(nil, fmt.Errorf("block %d: delHash %x not found in forest",
								blk, delH[:8]))
							return
						}
					}
					delMask.set(evs[k].localLeaf)
					delCount++
				}

				// 2. Prove deletions against pre-block state (N_b) BEFORE mutating!
				var tileProofIdx int32 = -1
				if delCount > 0 {
					if !fullBefore {
						// Partial tail tile at N_b: anchor directly at rootPosition63(N_b, r).
						tailLeaves := nBefore & (tileLeaves - 1)
						var localPos [tileLeaves]uint64
						for r := int(tileRows) - 1; r >= 0; r-- {
							if (tailLeaves>>uint(r))&1 == 0 {
								continue
							}
							rootIdx := uint16((tailLeaves >> uint(r)) &^ 1)
							anchor := rootPosition63(nBefore, uint8(r))
							localTargsBuf = localTargsBuf[:0]
							localFragsBuf = localFragsBuf[:0]
							tile.proveSubtree(uint8(r), rootIdx, delMask, &localTargsBuf, &localFragsBuf)
							for _, t := range localTargsBuf {
								localPos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
							}
							for _, pf := range localFragsBuf {
								res.directFrags = append(res.directFrags, directFragOut{
									blk: blk,
									frag: proofFragment{
										pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
										hash: pf.hash,
									},
								})
							}
						}
						for k := ei; k < ei+delCount; k++ {
							res.directTargs = append(res.directTargs, directTargetOut{
								blk:       blk,
								delCaller: evs[k].opIdx,
								pos63:     localPos[evs[k].localLeaf],
							})
						}
					} else {
						// Full tile at N_b: prove up to row 8 and defer stitching to Stage 4.
						localTargsBuf = localTargsBuf[:0]
						localFragsBuf = localFragsBuf[:0]
						tile.proveSubtree(tileRows, 0, delMask, &localTargsBuf, &localFragsBuf)

						callers := make([]uint32, delCount)
						locals := make([]uint8, delCount)
						for k := 0; k < delCount; k++ {
							callers[k] = evs[ei+k].opIdx
							locals[k] = evs[ei+k].localLeaf
						}
						targsCopy := make([]localTarget, len(localTargsBuf))
						copy(targsCopy, localTargsBuf)
						fragsCopy := make([]localProofFrag, len(localFragsBuf))
						copy(fragsCopy, localFragsBuf)

						tileProofIdx = int32(len(res.tileProofs))
						res.tileProofs = append(res.tileProofs, epochTileProofOut{
							blk:        blk,
							tileID:     tid,
							delCallers: callers,
							delLocals:  locals,
							localTargs: targsCopy,
							localFrags: fragsCopy,
						})
					}
				}

				// 3. Apply combined deletions + additions in ONE dirty rehash pass!
				// (dels < N_b and adds >= N_b occupy disjoint slots in tile.)
				dirty := delMask
				for k := ei; k < ei+delCount; k++ {
					tile.setLeaf(evs[k].localLeaf, emptyHash)
				}
				for k := ei + delCount; k < ej; k++ {
					if evs[k].kind == evAdd {
						tile.setLeaf(evs[k].localLeaf, blocks[blk].Adds[evs[k].opIdx].Hash)
						dirty.set(evs[k].localLeaf)
					}
				}
				if !dirty.isEmpty() {
					tile.updateDirty(dirty)
				}

				// 4. Emit upward Tier-1 event and/or post-block Tier-0 tail roots.
				if fullAfter {
					// Either already full (had a del) or just completed in this block.
					res.t1Events = append(res.t1Events, tier1Event{
						chunkID:    tid >> tileRows,
						blk:        blk,
						localTile:  uint8(tid & (tileLeaves - 1)),
						hasDel:     fullBefore && delCount > 0,
						hasUpdate:  true,
						isComplete: !fullBefore,
						newRoot:    tile.root(),
						tileDelRef: tileProofIdx,
					})
				} else if tid == (nAfter>>tileRows) && (nAfter&(tileLeaves-1)) != 0 {
					// Tile is the active partial tail tile at N_{b+1}: capture tail roots (rows 0..7).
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
					res.tail0Updates = append(res.tail0Updates, tail0UpdateOut{
						blk:  blk,
						data: tr,
					})
				}

				ei = ej
			}
		}

		// Store final post-epoch tile state ONCE!
		if tid == finalTailTileID && finalTailRem != 0 {
			cp := new(subtree256)
			*cp = *tile
			res.finalTail = cp
		} else {
			var exportBuf [tileLeaves]utreexo.Hash
			mask, live := tile.exportCompact(exportBuf[:0])
			res.finalMask = mask
			if len(live) > 0 {
				res.finalHashes = make([]utreexo.Hash, len(live))
				copy(res.finalHashes, live)
			}
			res.finalRoot = tile.root()
		}
	})

	if v := stage2Err.Load(); v != nil {
		// 100% atomic on error: Forest has not been modified at all!
		return nil, v.(error)
	}

	// =========================================================================
	// COMMIT POINT: All validation & 32-byte verification passed!
	// Capture pre-epoch Tier-0 tail roots BEFORE committing f.tailTile.
	// =========================================================================
	var initTail0 tailRoots8
	if opts.GenerateProofs {
		if initTailLeaves := numLeavesAt[0] & (tileLeaves - 1); initTailLeaves != 0 {
			for r := int(tileRows) - 1; r >= 0; r-- {
				if (initTailLeaves>>uint(r))&1 == 0 {
					continue
				}
				initTail0.roots[initTail0.count] = f.tailTile.nodeHash(uint8(r), uint16((initTailLeaves>>uint(r))&^1))
				initTail0.count++
			}
		}
	}

	// Commit final Tier-0 tiles (zero-copy ownership transfer), final tailTile,
	// and parallel 256-sharded posIdx.
	if finalTailRem == 0 {
		f.tailTile.reset()
	}
	f.tiles.cacheMu.Lock()
	for idx := range tileResults {
		res := &tileResults[idx]
		if res.finalTail != nil {
			f.tailTile = *res.finalTail
		} else if res.tileID < finalTailTileID {
			f.tiles.putOwnedCacheLocked(res.tileID, res.finalMask, res.finalHashes, res.finalRoot)
			res.finalHashes = nil
		}
	}
	f.tiles.cacheMu.Unlock()

	// Update numLeaves temporarily for readLeafHashLocked during posIdx collision readbacks.
	f.numLeaves = numLeavesAt[B]

	// Parallel 256-sharded posIdx commit (evict pre-epoch dels, insert surviving adds).
	// Safe to run concurrently because shards are disjoint and tiles are read-only here.
	var posErr atomic.Value
	f.pool.parallelFor(posShardCount, 4, func(_ int, s int) {
		if posErr.Load() != nil {
			return
		}
		sh := &f.posIdx.shards[s]
		for _, pd := range shardPreDels[s] {
			_, _ = sh.deleteKey(pd.hash, pd.leafPos, nil)
		}
		for _, sa := range shardSurvAdds[s] {
			if err := sh.insert(sa.hash, sa.packed, f.readLeafHashLocked); err != nil {
				posErr.CompareAndSwap(nil, err)
				return
			}
		}
	})
	if v := posErr.Load(); v != nil {
		return nil, v.(error)
	}

	// Record blockPrefix and per-block undo records so Undo works seamlessly back to genesis.
	for b := 0; b < B; b++ {
		f.blockPrefix = append(f.blockPrefix, numLeavesAt[b+1])
		f.numBlocks++
		delLo := delOffsets[b]
		delHi := delOffsets[b+1]
		f.undo.appendBlock(uint32(len(blocks[b].Adds)), numLeavesAt[b], delLeafPos[delLo:delHi], blocks[b].DelHashes)
	}

	// =========================================================================
	// FAST-FORWARD PATH (opts.GenerateProofs == false)
	// =========================================================================
	if !opts.GenerateProofs {
		// Group final full-tile root updates by chunk and update Tier 1 in parallel.
		type finalTileUpdate struct {
			tileID uint64
			root   utreexo.Hash
		}
		ftu := make([]finalTileUpdate, 0, numTouchedTiles)
		for idx := range tileResults {
			res := &tileResults[idx]
			if res.tileID < finalTailTileID {
				ftu = append(ftu, finalTileUpdate{tileID: res.tileID, root: res.finalRoot})
			}
		}
		// tileResults is already sorted by tileID -> already grouped by chunkID!
		type chunkRange struct {
			chunkID uint64
			lo, hi  int
		}
		var cRanges []chunkRange
		var maxChunk uint64
		for i := 0; i < len(ftu); {
			cid := ftu[i].tileID >> tileRows
			j := i + 1
			for j < len(ftu) && (ftu[j].tileID>>tileRows) == cid {
				j++
			}
			cRanges = append(cRanges, chunkRange{chunkID: cid, lo: i, hi: j})
			if cid >= maxChunk {
				maxChunk = cid + 1
			}
			i = j
		}
		// Pre-promote touched chunks in ascending chunkID order so parallel
		// workers operate on disjoint *subtree256 pointers with zero locks.
		ffChunks := make([]*subtree256, len(cRanges))
		for idx, cr := range cRanges {
			hasNonEmpty := false
			for k := cr.lo; k < cr.hi; k++ {
				if ftu[k].root != emptyHash {
					hasNonEmpty = true
					break
				}
			}
			ch, err := f.mid.getOrPromoteDirty(cr.chunkID, hasNonEmpty)
			if err != nil {
				return nil, fmt.Errorf("load mid chunk %d: %w", cr.chunkID, err)
			}
			ffChunks[idx] = ch
		}

		chunkRoots := make([]utreexo.Hash, len(cRanges))
		ffEmpty := make([]bool, len(cRanges))
		f.pool.parallelFor(len(cRanges), 4, func(_ int, idx int) {
			cr := cRanges[idx]
			ch := ffChunks[idx]
			if ch == nil {
				chunkRoots[idx] = emptyHash
				return
			}
			var dirty mask256
			for k := cr.lo; k < cr.hi; k++ {
				lt := uint8(ftu[k].tileID & (tileLeaves - 1))
				ch.setLeaf(lt, ftu[k].root)
				dirty.set(lt)
			}
			ch.updateDirty(dirty)
			if ch.isEmpty() {
				ffEmpty[idx] = true
				chunkRoots[idx] = emptyHash
			} else {
				chunkRoots[idx] = ch.root()
			}
		})
		for idx, cr := range cRanges {
			if ffEmpty[idx] {
				f.mid.markDirtyEmpty(cr.chunkID)
			}
		}

		// Update / append Tier 2 chunks once at epoch end.
		finalFullChunks := numLeavesAt[B] >> chunkRows
		for idx, cr := range cRanges {
			if cr.chunkID < f.top.numChunks {
				f.top.updateChunk(cr.chunkID, chunkRoots[idx])
			}
		}
		// Append any newly completed chunks (even all-empty ones) in ascending chunkID order.
		for cid := f.top.numChunks; cid < finalFullChunks; cid++ {
			var root utreexo.Hash
			ch, err := f.mid.getChunk(cid)
			if err != nil {
				return nil, fmt.Errorf("load mid chunk %d: %w", cid, err)
			}
			if ch != nil {
				root = ch.root()
			}
			f.top.appendChunk(root)
		}

		finalRoots := f.getRootsLocked()
		if opts.OnBlock != nil {
			for b := 0; b < B; b++ {
				delLo := delOffsets[b]
				delHi := delOffsets[b+1]
				var addIdxs []int32
				if delHi > delLo {
					addIdxs = append([]int32(nil), delAddIndex[delLo:delHi]...)
				}
				var roots []utreexo.Hash
				if b == B-1 {
					roots = finalRoots
				}
				br := BlockResult{
					Roots:      roots,
					NumLeaves:  numLeavesAt[b+1],
					AddIndexes: addIdxs,
				}
				if err := opts.OnBlock(b, &br); err != nil {
					return nil, err
				}
			}
			return nil, nil
		}

		results := make([]BlockResult, B)
		for b := 0; b < B; b++ {
			delLo := delOffsets[b]
			delHi := delOffsets[b+1]
			var addIdxs []int32
			if delHi > delLo {
				addIdxs = append([]int32(nil), delAddIndex[delLo:delHi]...)
			}
			results[b] = BlockResult{
				NumLeaves:  numLeavesAt[b+1],
				AddIndexes: addIdxs,
			}
		}
		results[B-1].Roots = finalRoots
		return results, nil
	}

	// =========================================================================
	// STAGE 3: Collect Tier-1 Events & Parallel Tier-1 Mid-Chunk Replay
	// =========================================================================

	// Collect per-block direct targets/fragments, tail0 updates, and block-indexed tileProofOuts.
	blockTileOuts := make([][]epochTileProofOut, B)
	blockDirectTargs := make([][]directTargetOut, B)
	blockDirectFrags := make([][]proofFragment, B)
	tail0Emitted := make([]bool, B)
	tail0Data := make([]tailRoots8, B)

	totalT1Events := 0
	for idx := range tileResults {
		totalT1Events += len(tileResults[idx].t1Events)
	}
	t1Events := make([]tier1Event, 0, totalT1Events)

	for idx := range tileResults {
		res := &tileResults[idx]
		// Remap tile-local tileProofIdx into block-level index in blockTileOuts[blk].
		localToBlockIdx := make([]int32, len(res.tileProofs))
		for pi, tp := range res.tileProofs {
			b := tp.blk
			localToBlockIdx[pi] = int32(len(blockTileOuts[b]))
			blockTileOuts[b] = append(blockTileOuts[b], tp)
		}
		for _, ev := range res.t1Events {
			if ev.tileDelRef >= 0 {
				ev.tileDelRef = localToBlockIdx[ev.tileDelRef]
			}
			t1Events = append(t1Events, ev)
		}
		for _, dt := range res.directTargs {
			blockDirectTargs[dt.blk] = append(blockDirectTargs[dt.blk], dt)
		}
		for _, df := range res.directFrags {
			blockDirectFrags[df.blk] = append(blockDirectFrags[df.blk], df.frag)
		}
		for _, tu := range res.tail0Updates {
			tail0Emitted[tu.blk] = true
			tail0Data[tu.blk] = tu.data
		}
	}

	// Sort Tier-1 events by (chunkID, blk, localTile) in parallel.
	t1Events = sortTier1EventsParallel(f.pool, t1Events)

	type chunkSpan struct {
		chunkID uint64
		lo, hi  int
	}
	chunkSpans := make([]chunkSpan, 0, len(t1Events)/4+1)
	for i := 0; i < len(t1Events); {
		cid := t1Events[i].chunkID
		j := i + 1
		for j < len(t1Events) && t1Events[j].chunkID == cid {
			j++
		}
		chunkSpans = append(chunkSpans, chunkSpan{chunkID: cid, lo: i, hi: j})
		i = j
	}

	// Capture pre-epoch Tier-1 tail roots BEFORE Stage 3 mutates f.mid chunks!
	var initTail1 tailRoots8
	if initTailTiles := (numLeavesAt[0] >> tileRows) & (tileLeaves - 1); initTailTiles != 0 {
		ch := f.mid.getTailChunk(numLeavesAt[0] >> chunkRows)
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

	// Pre-promote touched chunks in ascending chunkID order so Stage 3 workers
	// operate on disjoint *subtree256 pointers with zero locks.
	stage3Chunks := make([]*subtree256, len(chunkSpans))
	for idx, cs := range chunkSpans {
		ch, err := f.mid.getOrPromoteDirty(cs.chunkID, true)
		if err != nil {
			return nil, fmt.Errorf("load mid chunk %d: %w", cs.chunkID, err)
		}
		stage3Chunks[idx] = ch
	}

	type directTilePosOut struct {
		blk        uint32
		tileDelRef int32
		pos63      uint64
	}
	type tail1UpdateOut struct {
		blk  uint32
		data tailRoots8
	}

	chunkResults := make([]struct {
		chunkID       uint64
		emptyFinal    bool
		t2Events      []tier2Event
		chunkProofs   []epochChunkProofOut
		directTilePos []directTilePosOut
		directFrags   []directFragOut
		tail1Updates  []tail1UpdateOut
	}, len(chunkSpans))

	f.pool.parallelFor(len(chunkSpans), 4, func(_ int, idx int) {
		cs := chunkSpans[idx]
		cid := cs.chunkID
		evs := t1Events[cs.lo:cs.hi]
		ch := stage3Chunks[idx]
		res := &chunkResults[idx]
		res.chunkID = cid

		var localTargsBuf []localTarget
		var localFragsBuf []localProofFrag

		for ei := 0; ei < len(evs); {
			blk := evs[ei].blk
			ej := ei + 1
			for ej < len(evs) && evs[ej].blk == blk {
				ej++
			}

			nBefore := numLeavesAt[blk]
			nAfter := numLeavesAt[blk+1]
			fullBefore := cid < (nBefore >> chunkRows)
			fullAfter := cid < (nAfter >> chunkRows)

			// 1. Collect tile deletions for this block BEFORE mutating chunk.
			var delMask mask256
			delTileCount := 0
			for k := ei; k < ej; k++ {
				if evs[k].hasDel {
					delMask.set(evs[k].localTile)
					delTileCount++
				}
			}

			// 2. Prove touched tiles against pre-block chunk state at N_b.
			var chunkProofIdx int32 = -1
			if delTileCount > 0 {
				if !fullBefore {
					// Partial tail chunk at N_b: anchor directly at rootPosition63(N_b, 8+r).
					tailTiles := (nBefore >> tileRows) & (tileLeaves - 1)
					var localTilePos [tileLeaves]uint64
					for r := int(tileRows) - 1; r >= 0; r-- {
						if (tailTiles>>uint(r))&1 == 0 {
							continue
						}
						rootIdx := uint16((tailTiles >> uint(r)) &^ 1)
						anchor := rootPosition63(nBefore, tileRows+uint8(r))
						localTargsBuf = localTargsBuf[:0]
						localFragsBuf = localFragsBuf[:0]
						ch.proveSubtree(uint8(r), rootIdx, delMask, &localTargsBuf, &localFragsBuf)
						for _, t := range localTargsBuf {
							localTilePos[t.localIdx] = (anchor << t.relDepth) | uint64(t.relBits)
						}
						for _, pf := range localFragsBuf {
							res.directFrags = append(res.directFrags, directFragOut{
								blk: blk,
								frag: proofFragment{
									pos:  (anchor << pf.relDepth) | uint64(pf.relBits),
									hash: pf.hash,
								},
							})
						}
					}
					for k := ei; k < ej; k++ {
						if evs[k].hasDel {
							res.directTilePos = append(res.directTilePos, directTilePosOut{
								blk:        blk,
								tileDelRef: evs[k].tileDelRef,
								pos63:      localTilePos[evs[k].localTile],
							})
						}
					}
				} else {
					// Full chunk at N_b: prove up to row 16 and defer stitching to Stage 4.
					localTargsBuf = localTargsBuf[:0]
					localFragsBuf = localFragsBuf[:0]
					ch.proveSubtree(tileRows, 0, delMask, &localTargsBuf, &localFragsBuf)

					tileRefs := make([]int32, 0, delTileCount)
					tileLocals := make([]uint8, 0, delTileCount)
					for k := ei; k < ej; k++ {
						if evs[k].hasDel {
							tileRefs = append(tileRefs, evs[k].tileDelRef)
							tileLocals = append(tileLocals, evs[k].localTile)
						}
					}
					targsCopy := make([]localTarget, len(localTargsBuf))
					copy(targsCopy, localTargsBuf)
					fragsCopy := make([]localProofFrag, len(localFragsBuf))
					copy(fragsCopy, localFragsBuf)

					chunkProofIdx = int32(len(res.chunkProofs))
					res.chunkProofs = append(res.chunkProofs, epochChunkProofOut{
						blk:        blk,
						chunkID:    cid,
						tileRefs:   tileRefs,
						tileLocals: tileLocals,
						localTargs: targsCopy,
						localFrags: fragsCopy,
					})
				}
			}

			// 3. Apply all tile root updates for this block in ONE dirty rehash pass.
			var dirty mask256
			for k := ei; k < ej; k++ {
				if evs[k].hasUpdate {
					ch.setLeaf(evs[k].localTile, evs[k].newRoot)
					dirty.set(evs[k].localTile)
				}
			}
			if !dirty.isEmpty() {
				ch.updateDirty(dirty)
			}

			// 4. Emit upward Tier-2 event and/or post-block Tier-1 tail roots.
			if fullAfter {
				res.t2Events = append(res.t2Events, tier2Event{
					blk:         blk,
					chunkID:     cid,
					hasDel:      fullBefore && delTileCount > 0,
					hasUpdate:   true,
					isAppend:    !fullBefore,
					newRoot:     ch.root(),
					chunkDelRef: chunkProofIdx,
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
				res.tail1Updates = append(res.tail1Updates, tail1UpdateOut{
					blk:  blk,
					data: tr,
				})
			}

			ei = ej
		}

		res.emptyFinal = ch.isEmpty()
	})

	// Free chunks that ended completely empty after Stage 3.
	for idx := range chunkResults {
		if chunkResults[idx].emptyFinal {
			f.mid.markDirtyEmpty(chunkResults[idx].chunkID)
		}
	}

	// =========================================================================
	// STAGE 4: Tier-2 Top-Tree Replay, 3-Tier Root Stitching & Parallel Proof Assembly
	// =========================================================================
	blockChunkOuts := make([][]epochChunkProofOut, B)
	blockT2Events := make([][]tier2Event, B)
	blockTilePos := make([][]uint64, B)
	for b := 0; b < B; b++ {
		if len(blockTileOuts[b]) > 0 {
			blockTilePos[b] = make([]uint64, len(blockTileOuts[b]))
		}
	}
	tail1Emitted := make([]bool, B)
	tail1Data := make([]tailRoots8, B)

	for idx := range chunkResults {
		res := &chunkResults[idx]
		localToBlockIdx := make([]int32, len(res.chunkProofs))
		for pi, cp := range res.chunkProofs {
			b := cp.blk
			localToBlockIdx[pi] = int32(len(blockChunkOuts[b]))
			blockChunkOuts[b] = append(blockChunkOuts[b], cp)
		}
		for _, ev := range res.t2Events {
			if ev.chunkDelRef >= 0 {
				ev.chunkDelRef = localToBlockIdx[ev.chunkDelRef]
			}
			blockT2Events[ev.blk] = append(blockT2Events[ev.blk], ev)
		}
		for _, dtp := range res.directTilePos {
			blockTilePos[dtp.blk][dtp.tileDelRef] = dtp.pos63
		}
		for _, df := range res.directFrags {
			blockDirectFrags[df.blk] = append(blockDirectFrags[df.blk], df.frag)
		}
		for _, tu := range res.tail1Updates {
			tail1Emitted[tu.blk] = true
			tail1Data[tu.blk] = tu.data
		}
	}

	blockChunkPos := make([][]uint64, B)
	blockT2Frags := make([][]proofFragment, B)
	blockRoots := make([][]utreexo.Hash, B)

	curTail0 := initTail0
	curTail1 := initTail1

	var sortedDelChunks []uint64
	var delChunkIdxMap []int32
	var chunkPosBuf []uint64

	for b := 0; b < B; b++ {
		nBefore := numLeavesAt[b]
		nAfter := numLeavesAt[b+1]
		evs := blockT2Events[b]

		// 1. Prove Tier-2 chunks against pre-block f.top state at N_b.
		if len(evs) > 0 {
			sortedDelChunks = sortedDelChunks[:0]
			delChunkIdxMap = delChunkIdxMap[:0]
			// evs are already in ascending chunkID order (chunkResults iterated in ascending chunkID order!).
			for _, ev := range evs {
				if ev.hasDel {
					sortedDelChunks = append(sortedDelChunks, ev.chunkID)
					delChunkIdxMap = append(delChunkIdxMap, ev.chunkDelRef)
				}
			}
			if len(sortedDelChunks) > 0 {
				if cap(chunkPosBuf) < len(sortedDelChunks) {
					chunkPosBuf = make([]uint64, len(sortedDelChunks))
				} else {
					chunkPosBuf = chunkPosBuf[:len(sortedDelChunks)]
				}
				var frags []proofFragment
				f.top.proveChunks(nBefore, sortedDelChunks, chunkPosBuf, &frags)
				blockT2Frags[b] = frags

				cPos := make([]uint64, len(blockChunkOuts[b]))
				for i, ref := range delChunkIdxMap {
					cPos[ref] = chunkPosBuf[i]
				}
				blockChunkPos[b] = cPos
			}

			// 2. Apply existing-chunk updates, then append newly completed chunks in ascending chunkID order.
			for _, ev := range evs {
				if ev.hasUpdate && !ev.isAppend {
					f.top.updateChunk(ev.chunkID, ev.newRoot)
				}
			}
			for _, ev := range evs {
				if ev.isAppend {
					f.top.appendChunk(ev.newRoot)
				}
			}
		}

		// 3. Stitch complete post-block Roots from Tier 2 + carried-forward Tier 1 + carried-forward Tier 0.
		if (nAfter & (tileLeaves - 1)) == 0 {
			curTail0.count = 0
		} else if tail0Emitted[b] {
			curTail0 = tail0Data[b]
		}
		if ((nAfter >> tileRows) & (tileLeaves - 1)) == 0 {
			curTail1.count = 0
		} else if tail1Emitted[b] {
			curTail1 = tail1Data[b]
		}

		roots := make([]utreexo.Hash, 0, bits.OnesCount64(nAfter))
		roots = f.top.appendRoots(roots)
		for i := uint8(0); i < curTail1.count; i++ {
			roots = append(roots, curTail1.roots[i])
		}
		for i := uint8(0); i < curTail0.count; i++ {
			roots = append(roots, curTail0.roots[i])
		}
		blockRoots[b] = roots
	}

	// Parallel assembly of canonical BIP-0181 proofs across blocks 0..B-1.
	// Reuse per-worker frags/order scratch across epochs while keeping returned
	// BlockResult slices freshly allocated so callers never alias scratch buffers.
	if len(f.stage4Frags) < numWorkers {
		f.stage4Frags = make([][]proofFragment, numWorkers)
	}
	if len(f.stage4Order) < numWorkers {
		f.stage4Order = make([][]fragOrder, numWorkers)
	}
	assembled := make([]BlockResult, B)
	f.pool.parallelFor(B, 1, func(wid int, b int) {
		nDels := len(blocks[b].DelHashes)
		delLo := delOffsets[b]
		delHi := delOffsets[b+1]

		var addIdxs []int32
		if nDels > 0 {
			addIdxs = make([]int32, nDels)
			copy(addIdxs, delAddIndex[delLo:delHi])
		}

		if nDels == 0 {
			assembled[b] = BlockResult{
				Roots:      blockRoots[b],
				NumLeaves:  numLeavesAt[b+1],
				AddIndexes: addIdxs,
			}
			return
		}

		targets := make([]uint64, nDels)
		tilePos := blockTilePos[b]
		frags := f.stage4Frags[wid][:0]
		if need := len(blockDirectFrags[b]) + len(blockT2Frags[b]) + nDels*4; cap(frags) < need {
			frags = make([]proofFragment, 0, need)
		}
		frags = append(frags, blockDirectFrags[b]...)
		frags = append(frags, blockT2Frags[b]...)

		// Direct targets from partial tail tile.
		for _, dt := range blockDirectTargs[b] {
			targets[dt.delCaller] = dt.pos63
		}

		// Stitch Tier-1 chunks -> Tier-0 tile positions + Tier-1 proof fragments.
		cPosSlice := blockChunkPos[b]
		for ci, co := range blockChunkOuts[b] {
			cPos := cPosSlice[ci]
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
			for k, tref := range co.tileRefs {
				tilePos[tref] = localTilePos[co.tileLocals[k]]
			}
		}

		// Stitch Tier-0 tiles -> leaf targets + Tier-0 proof fragments.
		for ti, to := range blockTileOuts[b] {
			tPos := tilePos[ti]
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
			for k, caller := range to.delCallers {
				targets[caller] = localPos[to.delLocals[k]]
			}
		}

		// Canonical BIP-0181 proof ordering: sort compact 16-byte (pos, idx) pairs
		// instead of swapping 40-byte proofFragment structs during O(N log N) sort.
		var proofHashes []utreexo.Hash
		if len(frags) > 0 {
			order := f.stage4Order[wid]
			if cap(order) < len(frags) {
				order = make([]fragOrder, len(frags))
			} else {
				order = order[:len(frags)]
			}
			for i, pf := range frags {
				order[i] = fragOrder{pos: pf.pos, idx: uint32(i)}
			}
			slices.SortFunc(order, func(a, b fragOrder) int {
				if a.pos < b.pos {
					return -1
				}
				if a.pos > b.pos {
					return 1
				}
				return 0
			})
			proofHashes = make([]utreexo.Hash, len(frags))
			for i, o := range order {
				proofHashes[i] = frags[o.idx].hash
			}
			f.stage4Order[wid] = order[:0]
		}
		f.stage4Frags[wid] = frags[:0]

		assembled[b] = BlockResult{
			Proof: utreexo.Proof{
				Targets: targets,
				Proof:   proofHashes,
			},
			Roots:      blockRoots[b],
			NumLeaves:  numLeavesAt[b+1],
			AddIndexes: addIdxs,
		}
	})

	if opts.OnBlock != nil {
		for b := 0; b < B; b++ {
			if err := opts.OnBlock(b, &assembled[b]); err != nil {
				return nil, err
			}
		}
		return nil, nil
	}

	return assembled, nil
}
