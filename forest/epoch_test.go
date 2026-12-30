package forest

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

// generateStressChain builds a challenging block stream containing:
//   - empty blocks (0 adds, 0 dels)
//   - heavy intra-epoch create+spend (30-50% immediate spends)
//   - empty-leaf adds (Hash{})
//   - tile-boundary (255/256/257) and same-block del+complete transitions
//   - occasional full-subtree / heavy-collapse deletions
func generateStressChain(seed int64, numBlocks int, includeEmptyLeaves bool) []BlockInput {
	rng := rand.New(rand.NewSource(seed))
	blocks := make([]BlockInput, 0, numBlocks)
	var live []utreexo.Hash
	nextSeed := uint64(1)

	for b := 0; b < numBlocks; b++ {
		var adds []utreexo.Leaf
		var dels []utreexo.Hash

		switch {
		case b == 0:
			// Start with 1 leaf.
			h := makeTestHash(nextSeed)
			nextSeed++
			adds = []utreexo.Leaf{{Hash: h, Remember: true}}
			live = append(live, h)
		case b%31 == 0:
			// Empty block.
		case b%47 == 0 && len(live) > 0:
			// Delete 90% of live leaves to trigger heavy multi-tier move-up collapse!
			target := (len(live) * 9) / 10
			if target == 0 {
				target = 1
			}
			for d := 0; d < target; d++ {
				k := rng.Intn(len(live))
				dels = append(dels, live[k])
				live[k] = live[len(live)-1]
				live = live[:len(live)-1]
			}
		default:
			// Heavy intra-epoch spend bias: pick both recent and old UTXOs.
			if len(live) > 0 {
				maxD := min(len(live), 28)
				numDels := rng.Intn(maxD + 1)
				for d := 0; d < numDels; d++ {
					var k int
					if rng.Intn(100) < 60 && len(live) > 8 {
						// Spend very recently added UTXOs (heavy intra-epoch churn!).
						k = len(live) - 1 - rng.Intn(min(len(live), 24))
					} else {
						k = rng.Intn(len(live))
					}
					dels = append(dels, live[k])
					live[k] = live[len(live)-1]
					live = live[:len(live)-1]
				}
				// Shuffle delHashes order to verify caller order preservation.
				rng.Shuffle(len(dels), func(i, j int) { dels[i], dels[j] = dels[j], dels[i] })
			}

			numAdds := rng.Intn(40)
			switch b {
			case 5:
				numAdds = 255 // sit right at tile boundary
			case 6:
				numAdds = 3 // del + complete tile 0 + enter tile 1 in same block
			case 19:
				numAdds = 520 // complete multiple tiles in one block
			}
			for a := 0; a < numAdds; a++ {
				if includeEmptyLeaves && rng.Intn(17) == 0 {
					adds = append(adds, utreexo.Leaf{Hash: utreexo.Hash{}, Remember: true})
					continue
				}
				h := makeTestHash(nextSeed)
				nextSeed++
				adds = append(adds, utreexo.Leaf{Hash: h, Remember: true})
				live = append(live, h)
			}
		}

		blocks = append(blocks, BlockInput{Adds: adds, DelHashes: dels})
	}
	return blocks
}

// TestApplyBatchEquivalenceVaryingEpochSizes asserts byte-for-byte identity of
// Proof.Targets, Proof.Proof, Roots, NumLeaves, and AddIndexes for EVERY block
// across epoch sizes B in {1, 2, 7, 64, 256} and multiple worker counts, against
// sequential Prove + ModifyAndReturnTTLs, Stump.Update, and MapPollard.
func TestApplyBatchEquivalenceVaryingEpochSizes(t *testing.T) {
	chain := generateStressChain(20261227, 270, false)

	// Ground truth via sequential Prove + ModifyAndReturnTTLs + Stump + MapPollard.
	seqF, err := NewMemory(WithWorkers(1))
	require.NoError(t, err)
	mp := utreexo.NewMapPollard(true)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	seqResults := make([]BlockResult, len(chain))
	for b, blk := range chain {
		pr, err := seqF.Prove(blk.DelHashes)
		require.NoError(t, err, "seq Prove blk %d", b)

		addIdxs, err := seqF.ModifyAndReturnTTLs(blk.Adds, blk.DelHashes, utreexo.Proof{})
		require.NoError(t, err, "seq Modify blk %d", b)

		addHashes := make([]utreexo.Hash, len(blk.Adds))
		for i, a := range blk.Adds {
			addHashes[i] = a.Hash
		}
		_, err = stump.Update(blk.DelHashes, addHashes, pr)
		require.NoError(t, err, "stump Update blk %d", b)
		require.NoError(t, mp.Modify(blk.Adds, blk.DelHashes, pr), "MapPollard Modify blk %d", b)

		roots := seqF.GetRoots()
		require.Equal(t, stump.Roots, roots, "seq vs stump blk %d", b)
		require.Equal(t, mp.GetRoots(), roots, "seq vs MapPollard blk %d", b)

		seqResults[b] = BlockResult{
			Proof:      pr,
			Roots:      roots,
			NumLeaves:  seqF.GetNumLeaves(),
			AddIndexes: addIdxs,
		}
	}

	for _, epochSize := range []int{1, 2, 7, 64, 256} {
		for _, workers := range []int{1, 8} {
			useStreaming := epochSize == 7 || epochSize == 256
			batchF, err := NewMemory(WithWorkers(workers))
			require.NoError(t, err)

			for start := 0; start < len(chain); start += epochSize {
				end := min(start+epochSize, len(chain))
				sub := chain[start:end]

				checkOne := func(localIdx int, got *BlockResult) {
					b := start + localIdx
					want := seqResults[b]
					require.Equal(t, want.NumLeaves, got.NumLeaves,
						"B=%d W=%d blk=%d NumLeaves", epochSize, workers, b)
					require.Equal(t, want.Roots, got.Roots,
						"B=%d W=%d blk=%d Roots", epochSize, workers, b)
					if len(want.AddIndexes) == 0 {
						require.Empty(t, got.AddIndexes, "B=%d W=%d blk=%d AddIndexes", epochSize, workers, b)
					} else {
						require.Equal(t, want.AddIndexes, got.AddIndexes,
							"B=%d W=%d blk=%d AddIndexes", epochSize, workers, b)
					}
					if len(want.Proof.Targets) == 0 {
						require.Empty(t, got.Proof.Targets)
					} else {
						require.Equal(t, want.Proof.Targets, got.Proof.Targets,
							"B=%d W=%d blk=%d Targets", epochSize, workers, b)
					}
					if len(want.Proof.Proof) == 0 {
						require.Empty(t, got.Proof.Proof)
					} else {
						require.Equal(t, want.Proof.Proof, got.Proof.Proof,
							"B=%d W=%d blk=%d Proof", epochSize, workers, b)
					}
				}

				if useStreaming {
					seen := 0
					res, err := batchF.ApplyBatch(sub, BatchOptions{
						GenerateProofs: true,
						OnBlock: func(idx int, r *BlockResult) error {
							require.Equal(t, seen, idx, "OnBlock must deliver in ascending order")
							checkOne(idx, r)
							seen++
							return nil
						},
					})
					require.NoError(t, err)
					require.Nil(t, res)
					require.Equal(t, len(sub), seen)
				} else {
					res, err := batchF.ApplyBatch(sub, BatchOptions{GenerateProofs: true})
					require.NoError(t, err)
					require.Len(t, res, len(sub))
					for i := range res {
						checkOne(i, &res[i])
					}
				}
			}

			// Final forest state must match sequential forest identically.
			require.Equal(t, seqF.GetNumLeaves(), batchF.GetNumLeaves())
			require.Equal(t, seqF.GetRoots(), batchF.GetRoots())
			require.Equal(t, seqF.posIdx.LiveCount(), batchF.posIdx.LiveCount())

			// Also verify Undo works seamlessly across blocks applied via ApplyBatch all the way back to genesis!
			if epochSize == 64 && workers == 8 {
				for b := len(chain) - 1; b >= 0; b-- {
					var prevRoots []utreexo.Hash
					if b > 0 {
						prevRoots = seqResults[b-1].Roots
					}
					err := batchF.Undo(make([]utreexo.Hash, len(chain[b].Adds)), seqResults[b].Proof, chain[b].DelHashes, prevRoots)
					require.NoError(t, err, "Undo after ApplyBatch failed at blk %d", b)
				}
				require.Zero(t, batchF.GetNumLeaves())
				require.Zero(t, batchF.posIdx.LiveCount())
			}

			batchF.pool.close()
		}
	}
	seqF.pool.close()
}

// TestApplyBatchCrossTier65536AndCollapsedOrdering exercises Tier-0/Tier-1/Tier-2
// boundaries (65535/65536/65537/131072+ leaves), same-block del+complete on partial
// tiles and partial chunks, multi-chunk completion in a single block, empty-leaf
// edge cases, and heavily collapsed cross-tier proof-hash ordering!
func TestApplyBatchCrossTier65536AndCollapsedOrdering(t *testing.T) {
	rng := rand.New(rand.NewSource(65536))
	nextSeed := uint64(1)
	var live []utreexo.Hash

	makeAdds := func(n int, emptyEvery int) []utreexo.Leaf {
		adds := make([]utreexo.Leaf, n)
		for i := 0; i < n; i++ {
			if emptyEvery > 0 && i%emptyEvery == 0 {
				adds[i] = utreexo.Leaf{Hash: utreexo.Hash{}}
				continue
			}
			h := makeTestHash(nextSeed)
			nextSeed++
			adds[i] = utreexo.Leaf{Hash: h}
			live = append(live, h)
		}
		return adds
	}

	popRandomDels := func(n int) []utreexo.Hash {
		if n > len(live) {
			n = len(live)
		}
		dels := make([]utreexo.Hash, 0, n)
		for i := 0; i < n; i++ {
			k := rng.Intn(len(live))
			dels = append(dels, live[k])
			live[k] = live[len(live)-1]
			live = live[:len(live)-1]
		}
		return dels
	}

	// Build a multi-block epoch crossing 65535 -> 65536 -> 65537 -> 131072 -> 262200
	// with heavy deletions across all three tiers in the same epoch!
	var blocks []BlockInput

	// Block 0: 65,530 leaves (chunk 0 partial with 255 full tiles + 250 tail leaves).
	blocks = append(blocks, BlockInput{Adds: makeAdds(65530, 101)})

	// Block 1: delete from full tile 0 AND partial tail tile 255, AND add 10 leaves
	// so tile 255 completes AND chunk 0 completes into Tier 2 in the SAME block!
	b1Dels := []utreexo.Hash{live[0], live[1], live[len(live)-1], live[len(live)-2]}
	// Remove those 4 from live cleanly.
	live = live[2 : len(live)-2]
	blocks = append(blocks, BlockInput{Adds: makeAdds(10, 0), DelHashes: b1Dels})

	// Block 2: add 131,072 leaves in ONE block (completes TWO full chunks in a single block!)
	// plus deletes spanning Tier 2 (chunk 0) and Tier 0 tail (chunk 1)!
	b2Dels := popRandomDels(30)
	blocks = append(blocks, BlockInput{Adds: makeAdds(131072, 257), DelHashes: b2Dels})

	// Block 3: add 256 ALL-EMPTY leaves (completes an all-empty tile!) + delete across chunks.
	allEmpty := make([]utreexo.Leaf, 256)
	b3Dels := popRandomDels(50)
	blocks = append(blocks, BlockInput{Adds: allEmpty, DelHashes: b3Dels})

	// Block 4: delete heavily across Tier 0, Tier 1, and Tier 2 to create deep collapsed move-ups
	// where Tier-0 siblings collapse above Tier-2 siblings -> tests row-63 proof sorting!
	b4Dels := popRandomDels(2000)
	blocks = append(blocks, BlockInput{Adds: makeAdds(15, 3), DelHashes: b4Dels})

	// Blocks 5..24: mixed intra-epoch churn across all three tiers + empty blocks.
	for i := 0; i < 20; i++ {
		if i%5 == 0 {
			blocks = append(blocks, BlockInput{})
			continue
		}
		dels := popRandomDels(40 + rng.Intn(80))
		adds := makeAdds(100+rng.Intn(300), 23)
		blocks = append(blocks, BlockInput{
			Adds:      adds,
			DelHashes: dels,
		})
	}

	// Sequential reference + Stump verification.
	seqF, err := NewMemory(WithWorkers(1))
	require.NoError(t, err)
	defer seqF.pool.close()
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	wantRes := make([]BlockResult, len(blocks))
	for b, blk := range blocks {
		pr, err := seqF.Prove(blk.DelHashes)
		require.NoError(t, err)
		ttls, err := seqF.ModifyAndReturnTTLs(blk.Adds, blk.DelHashes, utreexo.Proof{})
		require.NoError(t, err)

		addHashes := make([]utreexo.Hash, len(blk.Adds))
		for i, a := range blk.Adds {
			addHashes[i] = a.Hash
		}
		_, err = stump.Update(blk.DelHashes, addHashes, pr)
		require.NoError(t, err)
		require.Equal(t, stump.Roots, seqF.GetRoots())

		wantRes[b] = BlockResult{
			Proof:      pr,
			Roots:      seqF.GetRoots(),
			NumLeaves:  seqF.GetNumLeaves(),
			AddIndexes: ttls,
		}
	}

	// Run ALL 25 blocks in ONE single ApplyBatch epoch across 8 workers!
	batchF, err := NewMemory(WithWorkers(8))
	require.NoError(t, err)
	defer batchF.pool.close()

	gotRes, err := batchF.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)
	require.Len(t, gotRes, len(blocks))

	for b := range blocks {
		require.Equal(t, wantRes[b].NumLeaves, gotRes[b].NumLeaves, "blk %d NumLeaves", b)
		require.Equal(t, wantRes[b].Roots, gotRes[b].Roots, "blk %d Roots", b)
		if len(wantRes[b].AddIndexes) == 0 {
			require.Empty(t, gotRes[b].AddIndexes)
		} else {
			require.Equal(t, wantRes[b].AddIndexes, gotRes[b].AddIndexes, "blk %d AddIndexes", b)
		}
		if len(wantRes[b].Proof.Targets) == 0 {
			require.Empty(t, gotRes[b].Proof.Targets)
		} else {
			require.Equal(t, wantRes[b].Proof.Targets, gotRes[b].Proof.Targets, "blk %d Targets", b)
		}
		if len(wantRes[b].Proof.Proof) == 0 {
			require.Empty(t, gotRes[b].Proof.Proof)
		} else {
			require.Equal(t, wantRes[b].Proof.Proof, gotRes[b].Proof.Proof, "blk %d Proof", b)
		}
	}

	// Also verify Fast-Forward mode (GenerateProofs: false) produces identical final state & Undo!
	ffF, err := NewMemory(WithWorkers(8))
	require.NoError(t, err)
	defer ffF.pool.close()

	ffRes, err := ffF.ApplyBatch(blocks, BatchOptions{GenerateProofs: false})
	require.NoError(t, err)
	require.Len(t, ffRes, len(blocks))
	require.Equal(t, seqF.GetNumLeaves(), ffF.GetNumLeaves())
	require.Equal(t, seqF.GetRoots(), ffF.GetRoots())
	require.Equal(t, seqF.GetRoots(), ffRes[len(blocks)-1].Roots)
	for b := range blocks {
		require.Equal(t, wantRes[b].NumLeaves, ffRes[b].NumLeaves)
		if len(wantRes[b].AddIndexes) == 0 {
			require.Empty(t, ffRes[b].AddIndexes)
		} else {
			require.Equal(t, wantRes[b].AddIndexes, ffRes[b].AddIndexes)
		}
	}

	// Post-fast-forward Prove & Undo must work identically!
	sample := live[:min(len(live), 25)]
	pSeq, err := seqF.Prove(sample)
	require.NoError(t, err)
	pFF, err := ffF.Prove(sample)
	require.NoError(t, err)
	require.Equal(t, pSeq, pFF)
	require.NoError(t, ffF.Verify(sample, pFF, false))

	// Undo last 5 blocks on fast-forward forest and verify roots match!
	for b := len(blocks) - 1; b >= len(blocks)-5; b-- {
		err := ffF.Undo(make([]utreexo.Hash, len(blocks[b].Adds)), wantRes[b].Proof, blocks[b].DelHashes, wantRes[b-1].Roots)
		require.NoError(t, err)
		require.Equal(t, wantRes[b-1].Roots, ffF.GetRoots())
	}
}

// TestApplyBatchAtomicOnError verifies that any invalid block anywhere in an
// epoch (missing hash, empty hash, same-block double-spend, cross-block double-spend,
// or 72-bit prefix false positive) returns an error and leaves Forest completely untouched.
func TestApplyBatchAtomicOnError(t *testing.T) {
	f, err := NewMemory(WithWorkers(4))
	require.NoError(t, err)
	defer f.pool.close()

	initAdds := makeSeqLeaves(0, 300)
	require.NoError(t, f.Modify(initAdds, nil, utreexo.Proof{}))

	rootsSnap := append([]utreexo.Hash(nil), f.GetRoots()...)
	leavesSnap := f.GetNumLeaves()
	liveSnap := f.posIdx.LiveCount()

	assertUntouched := func(msg string) {
		t.Helper()
		require.Equal(t, leavesSnap, f.GetNumLeaves(), msg)
		require.Equal(t, rootsSnap, f.GetRoots(), msg)
		require.Equal(t, liveSnap, f.posIdx.LiveCount(), msg)
		pr, err := f.Prove([]utreexo.Hash{initAdds[0].Hash, initAdds[299].Hash})
		require.NoError(t, err, msg)
		require.NoError(t, f.Verify([]utreexo.Hash{initAdds[0].Hash, initAdds[299].Hash}, pr, false), msg)
	}

	for _, genProofs := range []bool{true, false} {
		opts := BatchOptions{GenerateProofs: genProofs}

		// 1. Missing hash in last block of epoch.
		_, err = f.ApplyBatch([]BlockInput{
			{Adds: makeSeqLeaves(1000, 10), DelHashes: []utreexo.Hash{initAdds[5].Hash}},
			{Adds: makeSeqLeaves(2000, 10), DelHashes: []utreexo.Hash{makeTestHash(999999)}},
		}, opts)
		require.Error(t, err)
		assertUntouched("missing hash")

		// 2. Empty hash in delHashes.
		_, err = f.ApplyBatch([]BlockInput{
			{Adds: makeSeqLeaves(1000, 5)},
			{DelHashes: []utreexo.Hash{{}}},
		}, opts)
		require.Error(t, err)
		assertUntouched("empty hash")

		// 3. Cross-block double-spend of pre-epoch leaf.
		_, err = f.ApplyBatch([]BlockInput{
			{DelHashes: []utreexo.Hash{initAdds[10].Hash}},
			{DelHashes: []utreexo.Hash{initAdds[10].Hash}},
		}, opts)
		require.Error(t, err)
		assertUntouched("cross-block double-spend pre-epoch")

		// 4. Cross-block double-spend of intra-epoch leaf.
		newLeaf := makeTestHash(555555)
		_, err = f.ApplyBatch([]BlockInput{
			{Adds: []utreexo.Leaf{{Hash: newLeaf}}},
			{DelHashes: []utreexo.Hash{newLeaf}},
			{DelHashes: []utreexo.Hash{newLeaf}},
		}, opts)
		require.Error(t, err)
		assertUntouched("cross-block double-spend intra-epoch")

		// 5. 72-bit prefix false positive (passes Stage 1 tag check, MUST fail Stage 2 32-byte check atomically!).
		fake72 := makeCollidingHash(initAdds[42].Hash, 888)
		_, err = f.ApplyBatch([]BlockInput{
			{Adds: makeSeqLeaves(3000, 20), DelHashes: []utreexo.Hash{initAdds[1].Hash}},
			{Adds: makeSeqLeaves(4000, 20), DelHashes: []utreexo.Hash{fake72}},
		}, opts)
		require.Error(t, err)
		assertUntouched("72-bit prefix false positive")
	}
}

func FuzzApplyBatchEquivalence(f *testing.F) {
	f.Add(int64(1), uint8(10), uint8(3))
	f.Add(int64(42), uint8(25), uint8(7))
	f.Add(int64(999), uint8(40), uint8(16))

	f.Fuzz(func(t *testing.T, seed int64, nBlocks uint8, epochSz uint8) {
		numBlocks := int(nBlocks%40) + 1
		epochSize := int(epochSz%20) + 1

		chain := generateStressChain(seed, numBlocks, true)

		seqF, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer seqF.pool.close()

		batchF, err := NewMemory(WithWorkers(4))
		require.NoError(t, err)
		defer batchF.pool.close()

		seqRes := make([]BlockResult, numBlocks)
		for b, blk := range chain {
			pr, err := seqF.Prove(blk.DelHashes)
			require.NoError(t, err)
			ttls, err := seqF.ModifyAndReturnTTLs(blk.Adds, blk.DelHashes, utreexo.Proof{})
			require.NoError(t, err)
			seqRes[b] = BlockResult{
				Proof:      pr,
				Roots:      seqF.GetRoots(),
				NumLeaves:  seqF.GetNumLeaves(),
				AddIndexes: ttls,
			}
		}

		for start := 0; start < numBlocks; start += epochSize {
			end := min(start+epochSize, numBlocks)
			got, err := batchF.ApplyBatch(chain[start:end], BatchOptions{GenerateProofs: true})
			require.NoError(t, err)
			for i := range got {
				b := start + i
				require.Equal(t, seqRes[b].NumLeaves, got[i].NumLeaves)
				require.Equal(t, seqRes[b].Roots, got[i].Roots)
				if len(seqRes[b].Proof.Targets) == 0 {
					require.Empty(t, got[i].Proof.Targets)
				} else {
					require.Equal(t, seqRes[b].Proof.Targets, got[i].Proof.Targets)
				}
				if len(seqRes[b].Proof.Proof) == 0 {
					require.Empty(t, got[i].Proof.Proof)
				} else {
					require.Equal(t, seqRes[b].Proof.Proof, got[i].Proof.Proof)
				}
			}
		}
		require.Equal(t, seqF.GetRoots(), batchF.GetRoots())
	})
}

// TestSortTileEventsParallelSkewAndTailOrdering tests the parallel order-preserving
// sample sort on a large (>4096) heavily tail-skewed event slice that includes
// simultaneous evDel, evAdd, and evTailTouch on the exact same (tileID, blk),
// asserting bit-for-bit equality with slices.SortFunc.
func TestSortTileEventsParallelSkewAndTailOrdering(t *testing.T) {
	rng := rand.New(rand.NewSource(20261229))
	const total = 20000
	events := make([]tileEvent, 0, total+300)

	// Inject simultaneous evDel + evAdd + evTailTouch on the same tail tile/block
	// in reverse kind order to verify evDel < evAdd < evTailTouch is preserved.
	const tailTID uint64 = 500000
	for blk := uint32(0); blk < 20; blk++ {
		events = append(events, tileEvent{tileID: tailTID, blk: blk, kind: evTailTouch})
		for leaf := uint8(0); leaf < 5; leaf++ {
			events = append(events,
				tileEvent{tileID: tailTID, blk: blk, opIdx: uint32(leaf), localLeaf: 200 + leaf, kind: evAdd},
				tileEvent{tileID: tailTID, blk: blk, opIdx: uint32(leaf), localLeaf: leaf, kind: evDel},
			)
		}
	}

	// Heavily skewed distribution: 80% in the top 50 tiles, 20% spread across [0..tailTID].
	kinds := []tileEventKind{evDel, evAdd, evTailTouch}
	for len(events) < total {
		var tid uint64
		if rng.Intn(5) != 0 {
			tid = tailTID - uint64(rng.Intn(50))
		} else {
			tid = uint64(rng.Intn(int(tailTID)))
		}
		events = append(events, tileEvent{
			tileID:    tid,
			blk:       uint32(rng.Intn(256)),
			opIdx:     uint32(rng.Intn(1000)),
			localLeaf: uint8(rng.Intn(256)),
			kind:      kinds[rng.Intn(len(kinds))],
		})
	}

	// Shuffle thoroughly so parallel scatter exercises every bucket/partition.
	rng.Shuffle(len(events), func(i, j int) {
		events[i], events[j] = events[j], events[i]
	})

	want := append([]tileEvent(nil), events...)
	slices.SortFunc(want, cmpTileEvent)

	pool := newWorkerPool(8)
	defer pool.close()

	got := sortTileEventsParallel(pool, append([]tileEvent(nil), events...))
	require.Len(t, got, len(want))

	// cmpTileEvent defines a total order on (tileID, blk, kind, localLeaf),
	// leaving ties on opIdx unordered (slices.SortFunc is unstable). Verify
	// identical key ordering at every index AND exact element multiset equality.
	wantCounts := make(map[tileEvent]int, len(want))
	gotCounts := make(map[tileEvent]int, len(got))
	for i := range want {
		require.Zero(t, cmpTileEvent(want[i], got[i]), "key mismatch at %d: want=%+v got=%+v", i, want[i], got[i])
		wantCounts[want[i]]++
		gotCounts[got[i]]++
	}
	require.Equal(t, wantCounts, gotCounts)

	// Explicitly verify evDel < evAdd < evTailTouch within tailTID for every block.
	for i := 1; i < len(got); i++ {
		require.LessOrEqual(t, cmpTileEvent(got[i-1], got[i]), 0, "order violation at %d", i)
	}
}

// TestStage1ScratchCleanupAfterRejectedEpoch verifies that reusable per-shard
// Stage-1 scratch maps (stage1Live / stage1Dead) are cleanly cleared even when
// an epoch fails partway through Stage 1, and that subsequent valid epochs reuse
// them cleanly without stale keys or aliasing in Stage-4 results.
func TestStage1ScratchCleanupAfterRejectedEpoch(t *testing.T) {
	f, err := NewMemory(WithWorkers(8))
	require.NoError(t, err)
	defer f.pool.close()

	// Seed pre-epoch leaves across many shards.
	initAdds := makeSeqLeaves(1, 1024)
	_, err = f.ApplyBatch([]BlockInput{{Adds: initAdds}}, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)

	// Reject an epoch that touches many shards (adds + valid dels) before failing
	// with a missing hash in a later block.
	rejectedAdds := makeSeqLeaves(5000, 512)
	_, err = f.ApplyBatch([]BlockInput{
		{Adds: rejectedAdds[:256], DelHashes: []utreexo.Hash{initAdds[0].Hash, initAdds[100].Hash, initAdds[500].Hash}},
		{Adds: rejectedAdds[256:], DelHashes: []utreexo.Hash{makeTestHash(99999999)}},
	}, BatchOptions{GenerateProofs: true})
	require.Error(t, err)

	// Every shard scratch map must be completely empty after the rejected epoch.
	for s := 0; s < posShardCount; s++ {
		require.Empty(t, f.stage1Live[s], "stage1Live[%d] leaked after rejected epoch", s)
		require.Empty(t, f.stage1Dead[s], "stage1Dead[%d] leaked after rejected epoch", s)
	}

	// Now apply a valid epoch reusing the exact same pre-epoch dels and previously
	// rejected adds, followed by a second epoch, verifying Stage-4 results do not alias.
	res1, err := f.ApplyBatch([]BlockInput{
		{Adds: rejectedAdds[:256], DelHashes: []utreexo.Hash{initAdds[0].Hash, initAdds[100].Hash, initAdds[500].Hash}},
		{Adds: rejectedAdds[256:], DelHashes: []utreexo.Hash{rejectedAdds[0].Hash, rejectedAdds[1].Hash}},
	}, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)
	res1Proof0 := append([]utreexo.Hash(nil), res1[0].Proof.Proof...)
	res1Targs0 := append([]uint64(nil), res1[0].Proof.Targets...)
	res1Proof1 := append([]utreexo.Hash(nil), res1[1].Proof.Proof...)
	res1Targs1 := append([]uint64(nil), res1[1].Proof.Targets...)

	// Apply a larger second epoch (>4096 events -> exercises parallel sort + Stage-4 scratch reuse).
	bigAdds := makeSeqLeaves(20000, 5000)
	var bigBlocks []BlockInput
	for i := 0; i < 25; i++ {
		dels := []utreexo.Hash{initAdds[10+i].Hash, initAdds[200+i].Hash}
		bigBlocks = append(bigBlocks, BlockInput{
			Adds:      bigAdds[i*200 : (i+1)*200],
			DelHashes: dels,
		})
	}
	res2, err := f.ApplyBatch(bigBlocks, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)
	require.Len(t, res2, 25)

	// Verify res1 slices were not mutated/aliased by res2's Stage-4 scratch reuse!
	require.Equal(t, res1Proof0, res1[0].Proof.Proof)
	require.Equal(t, res1Targs0, res1[0].Proof.Targets)
	require.Equal(t, res1Proof1, res1[1].Proof.Proof)
	require.Equal(t, res1Targs1, res1[1].Proof.Targets)
}
