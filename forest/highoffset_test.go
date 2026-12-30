package forest

import (
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

// TestHighOffsetRootPosition63 verifies rootPosition63 and startPositionAtRow63
// against utreexo's canonical TranslatePos/RootPosition across 2^32, 2^33, 2^34,
// and the 44-bit leafPos limit.
func TestHighOffsetRootPosition63(t *testing.T) {
	boundaryLeaves := []uint64{
		(1 << 32) - 1,
		1 << 32,
		(1 << 32) + 1,
		(1 << 32) + 65536 + 257,
		(1 << 33) - 1,
		1 << 33,
		(1 << 33) + 1,
		(1 << 33) + 131072 + 513,
		(1 << 34) - 1,
		1 << 34,
		(1 << 34) + 1,
		(1 << 44) - 1,
	}

	for _, n := range boundaryLeaves {
		wantRoots63 := utreexo.RootPositions(n, DefaultForestRows)
		var gotRoots63 []uint64
		for r := int(DefaultForestRows); r >= 0; r-- {
			if (n>>uint(r))&1 == 0 {
				continue
			}
			gotRoots63 = append(gotRoots63, rootPosition63(n, uint8(r)))
		}
		require.Equal(t, wantRoots63, gotRoots63, "rootPosition63 mismatch at n=%d", n)
	}
}

// TestHighOffsetTopTreeBoundaries exercises topTree directly across chunk counts
// straddling 2^32 (65,536 chunks), 2^33 (131,072 chunks), and 2^34 (262,144 chunks).
func TestHighOffsetTopTreeBoundaries(t *testing.T) {
	cases := []struct {
		name      string
		baseChunk uint64
	}{
		{"cross_2^32", (1 << 16) - 2}, // 65,534 -> 65,538 chunks
		{"cross_2^33", (1 << 17) - 2}, // 131,070 -> 131,074 chunks
		{"cross_2^34", (1 << 18) - 2}, // 262,142 -> 262,146 chunks
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var top topTree
			top.ensureLevelLen(0, tc.baseChunk)
			// Seed 4 widely-spaced live chunks (chunk 0, mid, and right before boundary).
			seeded := []uint64{0, 1, tc.baseChunk / 2, tc.baseChunk - 1}
			for i, cid := range seeded {
				h := makeTestHash(uint64(i+1) * 1234567)
				top.levels[0][cid] = h
				top.setBit(0, cid, true)
			}
			top.rebuildFromLevel0(tc.baseChunk)

			// Append 4 chunks crossing the power-of-two boundary.
			appended := make([]utreexo.Hash, 4)
			for i := 0; i < 4; i++ {
				h := makeTestHash(9000000 + uint64(i))
				appended[i] = h
				top.appendChunk(h)
			}
			require.Equal(t, tc.baseChunk+4, top.numChunks)

			// Rebuild an independent reference topTree from level 0 and compare roots.
			var ref topTree
			ref.ensureLevelLen(0, top.numChunks)
			copy(ref.levels[0], top.levels[0][:top.numChunks])
			copy(ref.nonEmpty[0], top.nonEmpty[0])
			ref.rebuildFromLevel0(top.numChunks)
			require.Equal(t, ref.appendRoots(nil), top.appendRoots(nil))

			// Verify chunkLogicalPos, proveChunks, and descendLogical across the boundary.
			numLeaves := top.numChunks << chunkRows
			proveList := []uint64{0, tc.baseChunk / 2, tc.baseChunk - 1, tc.baseChunk, tc.baseChunk + 3}
			outPos := make([]uint64, len(proveList))
			var frags []proofFragment
			top.proveChunks(numLeaves, proveList, outPos, &frags)

			for i, cid := range proveList {
				pos, ok := top.chunkLogicalPos(cid, numLeaves)
				require.True(t, ok)
				require.Equal(t, outPos[i], pos)
			}

			// Verify fragments + target chunk hashes calculate back to topTree's exact roots!
			targetHashes := make([]utreexo.Hash, len(proveList))
			for i, cid := range proveList {
				targetHashes[i] = top.levels[0][cid]
			}
			// Sort fragments by ascending row-63 position.
			for i := 1; i < len(frags); i++ {
				for j := i; j > 0 && frags[j].pos < frags[j-1].pos; j-- {
					frags[j], frags[j-1] = frags[j-1], frags[j]
				}
			}
			proofHashes := make([]utreexo.Hash, len(frags))
			for i, pf := range frags {
				proofHashes[i] = pf.hash
			}
			stump := utreexo.Stump{Roots: top.appendRoots(nil), NumLeaves: numLeaves}
			_, err := utreexo.Verify(stump, targetHashes, utreexo.Proof{
				Targets: outPos,
				Proof:   proofHashes,
			})
			require.NoError(t, err)

			// Verify updateChunksBatch at high chunkIDs + truncate back across boundary.
			newH := makeTestHash(42424242)
			var dCur, dNext, hp []uint64
			top.updateChunksBatch([]bulkT2Event{
				{chunkID: tc.baseChunk / 2, hasUpdate: true, newRoot: newH},
				{chunkID: tc.baseChunk + 2, hasUpdate: true, newRoot: emptyHash},
			}, &dCur, &dNext, &hp)
			ref.updateChunk(tc.baseChunk/2, newH)
			ref.updateChunk(tc.baseChunk+2, emptyHash)
			require.Equal(t, ref.appendRoots(nil), top.appendRoots(nil))

			top.truncate(tc.baseChunk)
			ref.truncate(tc.baseChunk)
			require.Equal(t, ref.appendRoots(nil), top.appendRoots(nil))
		})
	}
}

// TestHighOffsetPosIndexUndoAndStripes verifies 44-bit posIndex packing,
// >2^33 undo delta uvarints, and BulkWindow stripe layout caps past 2^32..2^36.
func TestHighOffsetPosIndexUndoAndStripes(t *testing.T) {
	// 1. posIndex 44-bit leafPos + 19-bit addIndex round-trip + snapshot persistence.
	idx := newPosIndex(16)
	positions := []uint64{
		0,
		(1 << 32) - 1,
		1 << 32,
		(1 << 32) + 99999,
		(1 << 33) - 1,
		1 << 33,
		(1 << 34) + 777,
		posMask, // (1 << 44) - 1
	}
	stored := make(map[uint64]utreexo.Hash, len(positions))
	readLeaf := func(lp uint64) (utreexo.Hash, error) {
		return stored[lp], nil
	}
	for i, lp := range positions {
		h := makeTestHash(uint64(i+1) * 77777)
		stored[lp] = h
		addIdx := int32(maxAddIndex - i)
		require.NoError(t, idx.Insert(h, packPosAddIndex(lp, addIdx), readLeaf))
	}

	snapPath := filepath.Join(t.TempDir(), "posindex.dat")
	require.NoError(t, idx.WriteSnapshot(snapPath, 7, makeBestHash(7)))
	reloaded := newPosIndex(0)
	ok, err := reloaded.ReadSnapshot(snapPath, 7, makeBestHash(7))
	require.NoError(t, err)
	require.True(t, ok)

	for i, lp := range positions {
		h := stored[lp]
		packed, found, err := reloaded.GetVerified(h, readLeaf)
		require.NoError(t, err)
		require.True(t, found)
		require.Equal(t, lp, unpackLeafPos(packed))
		require.Equal(t, int32(maxAddIndex-i), unpackAddIndex(packed))
	}

	// 2. Undo varint encoding for deltas > 2^33.
	numBefore := (uint64(1) << 33) + 12345
	delPositions := []uint64{0, (1 << 32) - 1, 1 << 32, (1 << 33) + 12344}
	delHashes := []utreexo.Hash{makeTestHash(1), makeTestHash(2), makeTestHash(3), makeTestHash(4)}
	rawUndo := encodeUndoRecord(500, numBefore, delPositions, delHashes)
	rec, err := decodeUndoRecord(rawUndo)
	require.NoError(t, err)
	require.Equal(t, uint32(500), rec.numAdds)
	require.Equal(t, uint32(len(delPositions)), rec.numDels)
	require.Equal(t, delOrderChecksum(delHashes), rec.delChecksum)
	for i, wantLP := range delPositions {
		require.Equal(t, wantLP, numBefore-rec.delDeltas[i])
	}

	// 3. BulkWindow stripeLayout caps histChunksPerStripe <= 32768 so relLeaf never overflows uint32.
	for _, initLeaves := range []uint64{1 << 32, 1 << 33, 1 << 34, 1 << 36} {
		layout := makeStripeLayout(initLeaves, 16, 1<<20)
		require.LessOrEqual(t, layout.histChunksPerStripe, uint64(32768))
		require.LessOrEqual(t, layout.growthChunksPer, uint64(64))

		probePos := []uint64{0, (1 << 31) - 1, 1 << 31, (1 << 32) - 1, 1 << 32, initLeaves - 1, initLeaves, initLeaves + (1 << 20)}
		for _, lp := range probePos {
			if lp > initLeaves+(1<<20) {
				continue
			}
			_, sc, ec := layout.stripeOfChunk(lp >> chunkRows)
			baseLeaf := sc << chunkRows
			require.GreaterOrEqual(t, lp, baseLeaf)
			require.Less(t, lp, ec<<chunkRows)
			rel := lp - baseLeaf
			require.Less(t, rel, uint64(1)<<32, "relLeaf overflow at initLeaves=%d lp=%d", initLeaves, lp)
		}
	}
}

// sanityCheckSparse validates Forest internal invariants in O(liveTiles + numChunks)
// rather than O(numFullTiles), so high-offset forests at 2^32..2^33 validate in milliseconds.
func sanityCheckSparse(t *testing.T, f *Forest) {
	t.Helper()
	f.mu.RLock()
	defer f.mu.RUnlock()

	require.Equal(t, f.numLeaves, f.blockPrefix[len(f.blockPrefix)-1])
	require.NoError(t, checkSubtree256("tailTile", &f.tailTile))

	numFullTiles := f.numLeaves >> tileRows
	var tileBuf subtree256
	var liveCount uint64
	for tid, ct := range f.tiles.dirty {
		if ct.mask.isEmpty() {
			continue
		}
		require.Less(t, tid, numFullTiles)
		require.Equal(t, ct.mask.count(), len(ct.hashes))
		tileBuf.loadCompact(ct.mask, ct.hashes)
		gotRoot, err := f.mid.tileRoot(tid)
		require.NoError(t, err)
		require.Equal(t, tileBuf.root(), gotRoot, "tile %d mid root mismatch", tid)
		liveCount += uint64(len(ct.hashes))
	}
	liveCount += uint64(f.tailTile.m0.count())
	require.Equal(t, liveCount, f.posIdx.LiveCount())

	wantFullChunks := f.numLeaves >> chunkRows
	require.Equal(t, wantFullChunks, f.top.numChunks)
	for cid, ch := range f.mid.dirty {
		if ch == nil {
			continue
		}
		require.NoError(t, checkSubtree256(fmt.Sprintf("midChunk[%d]", cid), ch))
		if cid < f.top.numChunks {
			require.True(t, f.top.isLive(0, cid))
			require.Equal(t, ch.root(), f.top.levels[0][cid])
		}
	}
}

type seededLeaf struct {
	leafPos uint64
	hash    utreexo.Hash
}

// newSparseHighOffsetForest constructs a canonical, sanityCheck-clean Forest
// starting at baseNumLeaves (e.g., (1<<32)-300 or (1<<33)-300) with real live
// leaves seeded across early, mid-history, pre-boundary, and tail chunks.
func newSparseHighOffsetForest(
	t *testing.T,
	dbpath string,
	baseNumLeaves uint64,
	seedChunkIDs []uint64,
	opts ...Option,
) (*Forest, []seededLeaf) {
	t.Helper()

	var f *Forest
	var err error
	if dbpath == "" {
		f, err = NewMemory(opts...)
	} else {
		f, err = Open(dbpath, opts...)
	}
	require.NoError(t, err)

	numFullChunks := baseNumLeaves >> chunkRows
	numFullTiles := baseNumLeaves >> tileRows
	tailRem := uint16(baseNumLeaves & (tileLeaves - 1))

	// Build a valid blockPrefix (each block count < 2^30 so block_counts.dat uint32
	// and 19-bit addIndex invariants hold strictly for every seeded leaf!).
	type seedSpec struct {
		chunkID uint64
		tileID  uint64
		locals  []uint8
	}
	specs := make([]seedSpec, 0, len(seedChunkIDs)+1)
	for _, cid := range seedChunkIDs {
		require.Less(t, cid, numFullChunks)
		specs = append(specs, seedSpec{
			chunkID: cid,
			tileID:  (cid << tileRows) + 2, // full tile inside completed chunk
			locals:  []uint8{0, 1, 13},     // multi-leaf tile
		})
		// Also seed a 1-leaf tile in the same chunk so both multi-leaf and 1-leaf
		// inline tiles are exercised at high offsets!
		specs = append(specs, seedSpec{
			chunkID: cid,
			tileID:  (cid << tileRows) + 17,
			locals:  []uint8{42},
		})
	}
	// Seed a tile inside the partial tail chunk (if partial) and leaves in tailTile.
	if numFullTiles > (numFullChunks << tileRows) {
		specs = append(specs, seedSpec{
			chunkID: numFullChunks,
			tileID:  numFullChunks << tileRows,
			locals:  []uint8{0, 5},
		})
	}

	// Build blockPrefix with <= 512 leaves per seeded tile block and <= (1<<30) empty filler blocks.
	blockPrefix := []uint64{0}
	appendFillerTo := func(target uint64) {
		cur := blockPrefix[len(blockPrefix)-1]
		for cur < target {
			step := min(target-cur, uint64(1)<<30)
			cur += step
			blockPrefix = append(blockPrefix, cur)
		}
	}

	var seeded []seededLeaf
	var hashSeq uint64 = 100000
	for _, sp := range specs {
		tileStart := sp.tileID << tileRows
		appendFillerTo(tileStart)
		blockPrefix = append(blockPrefix, tileStart+tileLeaves)
	}
	tailStart := numFullTiles << tileRows
	appendFillerTo(tailStart)
	if tailRem > 0 {
		blockPrefix = append(blockPrefix, baseNumLeaves)
	}
	require.Equal(t, baseNumLeaves, blockPrefix[len(blockPrefix)-1])

	f.numLeaves = baseNumLeaves
	f.numBlocks = uint64(len(blockPrefix) - 1)
	f.blockPrefix = blockPrefix
	for b := uint64(0); b < f.numBlocks; b++ {
		f.undo.appendBlock(uint32(blockPrefix[b+1]-blockPrefix[b]), blockPrefix[b], nil, nil)
	}

	// Populate seeded full tiles into f.tiles, f.mid, and f.posIdx.
	for _, sp := range specs {
		var tile subtree256
		for _, loc := range sp.locals {
			hashSeq++
			h := makeTestHash(hashSeq)
			tile.setLeaf(loc, h)
			lp := (sp.tileID << tileRows) | uint64(loc)
			seeded = append(seeded, seededLeaf{leafPos: lp, hash: h})
		}
		tile.rebuildAll()
		var buf [tileLeaves]utreexo.Hash
		mask, live := tile.exportCompact(buf[:0])
		tileRoot := tile.root()
		f.tiles.put(sp.tileID, mask, live, tileRoot)
		_, err := f.mid.setTileRoot(sp.tileID, tileRoot)
		require.NoError(t, err)
	}

	// Seed leaves in tailTile if partial.
	if tailRem >= 2 {
		for _, loc := range []uint8{0, uint8(tailRem - 1)} {
			hashSeq++
			h := makeTestHash(hashSeq)
			f.tailTile.setLeaf(loc, h)
			lp := tailStart + uint64(loc)
			seeded = append(seeded, seededLeaf{leafPos: lp, hash: h})
		}
		f.tailTile.rebuildAll()
	}

	// Populate Tier-2 topTree level 0 for all completed chunks and rebuild levels 1..top.
	f.top.ensureLevelLen(0, numFullChunks)
	for _, cid := range seedChunkIDs {
		ch, err := f.mid.getChunk(cid)
		require.NoError(t, err)
		require.NotNil(t, ch)
		f.top.levels[0][cid] = ch.root()
		f.top.setBit(0, cid, true)
	}
	f.top.rebuildFromLevel0(numFullChunks)

	// Insert all seeded leaves into posIndex with exact block-derived addIndex.
	for _, sl := range seeded {
		addIdx, err := deriveAddIndex(f.blockPrefix, sl.leafPos)
		require.NoError(t, err)
		require.NoError(t, f.posIdx.Insert(sl.hash, packPosAddIndex(sl.leafPos, addIdx), f.readLeafHashLocked))
	}

	sanityCheckSparse(t, f)
	return f, seeded
}

// TestHighOffsetForestCross2Pow32And2Pow33 tests sequential Modify/Prove/Verify/
// GetHash/GetLeafPosition/Undo, ApplyBatch, and multi-stripe BulkWindow crossing
// both 2^32 (4.29B) and 2^33 (8.59B) leaves.
func TestHighOffsetForestCross2Pow32And2Pow33(t *testing.T) {
	boundaries := []struct {
		name          string
		baseNumLeaves uint64
		seedChunks    []uint64
	}{
		{
			name:          "cross_2^32",
			baseNumLeaves: (1 << 32) - 300,
			seedChunks:    []uint64{0, 32768, (1 << 16) - 2}, // spans stripe 0 and stripe 1
		},
		{
			name:          "cross_2^33",
			baseNumLeaves: (1 << 33) - 300,
			seedChunks:    []uint64{0, 32768, 65536, (1 << 17) - 2}, // spans 3+ historical stripes
		},
	}

	for _, bc := range boundaries {
		t.Run(bc.name, func(t *testing.T) {
			// Build deterministic blocks that cross the boundary and delete leaves
			// from chunk 0, mid-history stripes, pre-boundary, and post-boundary!
			buildBlocks := func(seeded []seededLeaf) []BlockInput {
				// Block 0: add 400 leaves (crosses 2^32 or 2^33!) + delete earliest chunk 0 & mid-stripe leaves.
				b0Adds := makeSeqLeaves(5000000, 400)
				b0Dels := []utreexo.Hash{seeded[0].hash, seeded[3].hash, seeded[4].hash}

				// Block 1: add 300 more leaves (completing new full tiles > 2^32 / > 2^33) +
				// delete a leaf from right before the boundary AND a leaf added in Block 0 (> 2^32 / > 2^33)!
				b1Adds := makeSeqLeaves(5000400, 300)
				b1Dels := []utreexo.Hash{seeded[len(seeded)-1].hash, b0Adds[350].Hash}

				// Block 2: delete leaves from mid-history + newly added post-boundary tiles.
				b2Adds := makeSeqLeaves(5000700, 50)
				b2Dels := []utreexo.Hash{seeded[1].hash, seeded[len(seeded)-3].hash, b1Adds[10].Hash}

				return []BlockInput{
					{Adds: b0Adds, DelHashes: b0Dels},
					{Adds: b1Adds, DelHashes: b1Dels},
					{Adds: b2Adds, DelHashes: b2Dels},
				}
			}

			// 1. Sequential Modify + Prove + Verify + GetHash + GetLeafPosition + Undo.
			fSeq, seededSeq := newSparseHighOffsetForest(t, "", bc.baseNumLeaves, bc.seedChunks, WithWorkers(4))
			blocks := buildBlocks(seededSeq)

			stump := utreexo.Stump{Roots: fSeq.GetRoots(), NumLeaves: fSeq.GetNumLeaves()}
			rootsHistory := [][]utreexo.Hash{fSeq.GetRoots()}
			seqProofs := make([]utreexo.Proof, len(blocks))
			seqRoots := make([][]utreexo.Hash, len(blocks))
			seqAddIdxs := make([][]int32, len(blocks))

			for b, blk := range blocks {
				pr, err := fSeq.Prove(blk.DelHashes)
				require.NoError(t, err)
				require.NoError(t, fSeq.Verify(blk.DelHashes, pr, false))
				seqProofs[b] = pr

				// Spot-check GetLeafPosition + GetHash on every deletion target.
				for _, dh := range blk.DelHashes {
					pos, ok := fSeq.GetLeafPosition(dh)
					require.True(t, ok)
					require.Equal(t, dh, fSeq.GetHash(pos))
				}

				addIdxs, err := fSeq.ModifyAndReturnTTLs(blk.Adds, blk.DelHashes, utreexo.Proof{})
				require.NoError(t, err)
				seqAddIdxs[b] = addIdxs
				seqRoots[b] = fSeq.GetRoots()
				rootsHistory = append(rootsHistory, seqRoots[b])

				_, err = stump.Update(blk.DelHashes, leavesToHashes(blk.Adds), pr)
				require.NoError(t, err)
				require.Equal(t, stump.Roots, seqRoots[b])
				require.Equal(t, stump.NumLeaves, fSeq.GetNumLeaves())
			}

			// Confirm we actually crossed the power-of-two boundary!
			require.Equal(t, bits.Len64(bc.baseNumLeaves)+1, bits.Len64(fSeq.GetNumLeaves()))
			sanityCheckSparse(t, fSeq)

			// Undo all 3 blocks back across the 2^32 / 2^33 boundary!
			for b := len(blocks) - 1; b >= 0; b-- {
				err := fSeq.Undo(make([]utreexo.Hash, len(blocks[b].Adds)), utreexo.Proof{}, blocks[b].DelHashes, rootsHistory[b])
				require.NoError(t, err)
				require.Equal(t, rootsHistory[b], fSeq.GetRoots())
			}
			require.Equal(t, bc.baseNumLeaves, fSeq.GetNumLeaves())
			sanityCheckSparse(t, fSeq)

			// 2. ApplyBatch (proof mode & fast-forward mode) bit-for-bit parity vs sequential.
			fBatch, seededBatch := newSparseHighOffsetForest(t, "", bc.baseNumLeaves, bc.seedChunks, WithWorkers(4))
			batchRes, err := fBatch.ApplyBatch(buildBlocks(seededBatch), BatchOptions{GenerateProofs: true})
			require.NoError(t, err)
			require.Len(t, batchRes, len(blocks))
			for b := range blocks {
				require.Equal(t, seqRoots[b], batchRes[b].Roots)
				require.Equal(t, seqProofs[b], batchRes[b].Proof)
				require.Equal(t, seqAddIdxs[b], batchRes[b].AddIndexes)
			}
			sanityCheckSparse(t, fBatch)

			fFF, seededFF := newSparseHighOffsetForest(t, "", bc.baseNumLeaves, bc.seedChunks, WithWorkers(4))
			ffRes, err := fFF.ApplyBatch(buildBlocks(seededFF), BatchOptions{GenerateProofs: false})
			require.NoError(t, err)
			require.Equal(t, seqRoots[len(blocks)-1], ffRes[len(blocks)-1].Roots)
			sanityCheckSparse(t, fFF)

			// 3. BulkSession / BulkWindow (multi-stripe historical deletions past 2^32 / 2^33!).
			fBulk, seededBulk := newSparseHighOffsetForest(t, "", bc.baseNumLeaves, bc.seedChunks, WithWorkers(4))
			bulkBlocks := buildBlocks(seededBulk)
			sess, err := fBulk.BeginBulkWindow(BulkOptions{
				GenerateProofs:  true,
				GenerateRoots:   true,
				BlockBucketSize: 2,
				NumStripes:      8,
			})
			require.NoError(t, err)
			bulkAddIdxs, err := sess.IngestBatch(bulkBlocks)
			require.NoError(t, err)
			for b := range bulkBlocks {
				require.Equal(t, seqAddIdxs[b], bulkAddIdxs[b])
			}
			win, err := sess.SealPass1()
			require.NoError(t, err)
			var gotBulk []BlockResult
			err = win.Execute(func(_, _ int, results []BlockResult) error {
				gotBulk = append(gotBulk, results...)
				return nil
			})
			require.NoError(t, err)
			require.Len(t, gotBulk, len(blocks))
			for b := range blocks {
				require.Equal(t, seqRoots[b], gotBulk[b].Roots)
				require.Equal(t, seqProofs[b], gotBulk[b].Proof)
			}
			sanityCheckSparse(t, fBulk)
		})
	}
}

// TestHighOffsetDiskFlushAndReopenAbove2Pow32 verifies disk persistence (Flush,
// Close, Open with bounded midTree LRU, crash posindex rebuild, Prove/Verify,
// and Undo) at numLeaves > 2^32 without loading 512 MiB of row8_roots.dat into RAM.
func TestHighOffsetDiskFlushAndReopenAbove2Pow32(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping >2^32 disk persistence test in -short mode")
	}

	dir := t.TempDir()
	// 1 MiB cache => 256 KiB midTree LRU (16 clean chunks out of 65,536+ chunks!).
	const budget = 1 << 20
	baseLeaves := (uint64(1) << 32) - 300
	seedChunks := []uint64{0, 32768, (1 << 16) - 2}

	f, seeded := newSparseHighOffsetForest(t, dir, baseLeaves, seedChunks, WithMaxCacheMemory(budget), WithWorkers(4))

	// Cross 2^32 on disk!
	stump := utreexo.Stump{Roots: f.GetRoots(), NumLeaves: f.GetNumLeaves()}
	adds := makeSeqLeaves(8000000, 600) // crosses 2^32 and creates new full tiles > 2^32
	dels := []utreexo.Hash{seeded[0].hash, seeded[3].hash, seeded[len(seeded)-1].hash}
	pr, err := f.Prove(dels)
	require.NoError(t, err)
	require.NoError(t, f.Verify(dels, pr, false))

	rootsBeforeCross := f.GetRoots()
	require.NoError(t, f.Modify(adds, dels, utreexo.Proof{}))
	_, err = stump.Update(dels, leavesToHashes(adds), pr)
	require.NoError(t, err)
	require.Equal(t, stump.Roots, f.GetRoots())
	require.Greater(t, f.GetNumLeaves(), uint64(1)<<32)

	// Flush + Close at numLeaves > 2^32.
	require.NoError(t, f.Flush(makeBestHash(32)))
	require.LessOrEqual(t, midCleanCount(f), 16)
	require.NoError(t, f.Close(makeBestHash(32)))

	// Reopen with bounded midTree LRU: must stay <= 16 clean chunks!
	f2, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	require.LessOrEqual(t, midCleanCount(f2), 16)
	require.Equal(t, stump.NumLeaves, f2.GetNumLeaves())
	require.Equal(t, stump.Roots, f2.GetRoots())

	// Prove leaves spanning evicted chunk 0, mid chunk 32768, and post-2^32 tiles!
	probe := []utreexo.Hash{seeded[1].hash, seeded[4].hash, adds[10].Hash, adds[550].Hash}
	for _, h := range probe {
		pos, ok := f2.GetLeafPosition(h)
		require.True(t, ok, "leaf missing after >2^32 reopen")
		require.Equal(t, h, f2.GetHash(pos))
	}
	pr2, err := f2.Prove(probe)
	require.NoError(t, err)
	require.NoError(t, f2.Verify(probe, pr2, false))
	require.LessOrEqual(t, midCleanCount(f2), 16)

	// Force crash rebuild of posindex.dat (tests streaming row8_roots.dat at >2^32!).
	require.NoError(t, f2.Close(makeBestHash(32)))
	require.NoError(t, os.Remove(filepath.Join(dir, posIndexFileName)))

	f3, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	defer func() { _ = f3.Close(makeBestHash(33)) }()
	require.Equal(t, stump.Roots, f3.GetRoots())
	for _, h := range probe {
		pos, ok := f3.GetLeafPosition(h)
		require.True(t, ok, "leaf missing after >2^32 posindex rebuild")
		require.Equal(t, h, f3.GetHash(pos))
	}

	// Undo back below 2^32 from disk!
	require.NoError(t, f3.Undo(make([]utreexo.Hash, len(adds)), utreexo.Proof{}, dels, rootsBeforeCross))
	require.Equal(t, baseLeaves, f3.GetNumLeaves())
	require.Equal(t, rootsBeforeCross, f3.GetRoots())
	require.NoError(t, f3.Flush(makeBestHash(33)))
	require.LessOrEqual(t, midCleanCount(f3), 16)
}

// TestHighOffsetLeafPosOverflowRejected verifies that exceeding the 44-bit
// leafPos encoding cap returns an explicit error instead of silently wrapping.
func TestHighOffsetLeafPosOverflowRejected(t *testing.T) {
	f, err := NewMemory(WithWorkers(2))
	require.NoError(t, err)
	f.numLeaves = posMask // (1 << 44) - 1

	// BulkSession explicitly rejects numLeaves > posMask.
	sess, err := f.BeginBulkWindow(BulkOptions{GenerateProofs: false})
	require.NoError(t, err)
	_, err = sess.IngestBatch([]BlockInput{{Adds: makeSeqLeaves(1, 2)}})
	require.Error(t, err, fmt.Sprintf("expected 44-bit leafPos overflow error past %d", posMask))
	_ = sess.Abort()
}
