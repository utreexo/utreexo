package forest

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"sync"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

func leavesToHashes(leaves []utreexo.Leaf) []utreexo.Hash {
	if len(leaves) == 0 {
		return nil
	}
	hs := make([]utreexo.Hash, len(leaves))
	for i, l := range leaves {
		hs[i] = l.Hash
	}
	return hs
}

// stumpUpdateBatched avoids Stump.add's O(N^2) rootsToDestory scan on 65,536-leaf
// single-call additions by feeding additions in 256-leaf slices.
func stumpUpdateBatched(t *testing.T, s *utreexo.Stump, dels []utreexo.Hash, adds []utreexo.Leaf, proof utreexo.Proof) {
	t.Helper()
	if len(dels) > 0 || len(adds) == 0 {
		_, err := s.Update(dels, nil, proof)
		require.NoError(t, err)
	}
	hs := leavesToHashes(adds)
	for off := 0; off < len(hs); off += 256 {
		end := min(off+256, len(hs))
		_, err := s.Update(nil, hs[off:end], utreexo.Proof{})
		require.NoError(t, err)
	}
}

// makeSparseChunkBlock builds a single 65,536-leaf chunk containing live leaves
// only at the specified (localTile, localLeaf) slots (all other positions empty)
// so tests can create dozens of real Tier-1 chunks in milliseconds.
func makeSparseChunkBlock(seedBase uint64, liveSlots [][2]int) ([]utreexo.Leaf, []utreexo.Hash) {
	adds := make([]utreexo.Leaf, chunkLeaves)
	live := make([]utreexo.Hash, 0, len(liveSlots))
	for i, sl := range liveSlots {
		idx := sl[0]*tileLeaves + sl[1]
		h := makeTestHash(seedBase + uint64(i) + 1)
		adds[idx] = utreexo.Leaf{Hash: h, Remember: true}
		live = append(live, h)
	}
	return adds, live
}

func midCleanCount(f *Forest) int {
	f.mid.cacheMu.Lock()
	defer f.mid.cacheMu.Unlock()
	return len(f.mid.cleanMap)
}

func midInlineCount(f *Forest) int {
	f.mid.cacheMu.Lock()
	defer f.mid.cacheMu.Unlock()
	return len(f.mid.inlineTile)
}

func midIsInline(f *Forest, cid uint64) (uint8, bool) {
	f.mid.cacheMu.Lock()
	defer f.mid.cacheMu.Unlock()
	lt, ok := f.mid.inlineTile[cid]
	return lt, ok
}

// TestMidTreeLRUEvictionAndReload verifies that Tier-1 midTree stays strictly
// within its 25% share of WithMaxCacheMemory, evicts cold multi-tile chunks
// cleanly, reloads them on demand from row8_roots.dat across every operation
// (GetHash, GetLeafPosition, Prove, Modify, Undo, ApplyBatch, BulkWindow,
// Open, and posindex crash rebuild), and maintains bit-for-bit parity with
// utreexo.Stump/Pollard.
func TestMidTreeLRUEvictionAndReload(t *testing.T) {
	dir := t.TempDir()
	// 256 KiB total cache => 64 KiB midTree budget = exactly 4 clean chunks!
	const budget = 16 * midChunkMemCost // 256 KiB
	f, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	require.Equal(t, 4, f.mid.maxCleanChunks)

	stump := utreexo.Stump{}
	chunkLive := make([][]utreexo.Hash, 12)

	// Build 12 completed multi-tile chunks (each with 1 multi-leaf tile + 1 single-leaf
	// inline tile so both Tier-0 paths are exercised inside evicted Tier-1 chunks).
	for c := 0; c < 12; c++ {
		slots := [][2]int{
			{0, 0}, {0, 1}, {0, 7}, // multi-leaf tile (localTile 0)
			{13, 42},   // 1-leaf inline tile (localTile 13)
			{255, 255}, // 1-leaf inline tile at chunk end (localTile 255)
		}
		adds, live := makeSparseChunkBlock(uint64(c+1)*1000, slots)
		chunkLive[c] = live

		require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
		stumpUpdateBatched(t, &stump, nil, adds, utreexo.Proof{})
	}

	// Add a partial tail chunk (chunk 12: 3 full tiles + 17 tail leaves).
	tailAdds := make([]utreexo.Leaf, 3*tileLeaves+17)
	var tailLive []utreexo.Hash
	for _, idx := range []int{0, 1, 256, 512, 3*tileLeaves + 5, 3*tileLeaves + 16} {
		h := makeTestHash(900000 + uint64(idx))
		tailAdds[idx] = utreexo.Leaf{Hash: h, Remember: true}
		tailLive = append(tailLive, h)
	}
	require.NoError(t, f.Modify(tailAdds, nil, utreexo.Proof{}))
	stumpUpdateBatched(t, &stump, nil, tailAdds, utreexo.Proof{})
	require.Equal(t, stump.Roots, f.GetRoots())

	// Flush: 12 completed multi-tile chunks vs maxCleanChunks=4 must evict 8 chunks!
	require.NoError(t, f.Flush(makeBestHash(1)))
	require.Equal(t, 4, midCleanCount(f))
	require.True(t, f.mid.hasEvictions())
	require.True(t, f.mid.hasTailChunk)
	require.NotNil(t, f.mid.tailChunk)
	require.NoError(t, f.sanityCheck())

	// Verify cold evicted chunks (chunks 0..7), warm chunks (8..11), and tail chunk
	// via GetLeafPosition, GetHash, and Prove/Verify.
	verifySample := func(cur *Forest) {
		t.Helper()
		var targets []utreexo.Hash
		for c := 0; c < 12; c++ {
			for _, h := range chunkLive[c] {
				pos, ok := cur.GetLeafPosition(h)
				require.True(t, ok, "chunk %d leaf missing", c)
				require.Equal(t, h, cur.GetHash(pos), "chunk %d GetHash mismatch", c)
			}
			targets = append(targets, chunkLive[c][0], chunkLive[c][len(chunkLive[c])-1]) // multi-leaf + 1-leaf inline
		}
		targets = append(targets, tailLive[0], tailLive[len(tailLive)-1])
		pr, err := cur.Prove(targets)
		require.NoError(t, err)
		require.NoError(t, cur.Verify(targets, pr, false))
		require.LessOrEqual(t, midCleanCount(cur), 4)
	}
	verifySample(f)

	// Mutate cold evicted chunks via Modify (deleting both multi-leaf and inline leaves),
	// flush, close, and reopen with the same 4-chunk cap.
	delCold := []utreexo.Hash{chunkLive[0][1], chunkLive[0][3], chunkLive[2][4], chunkLive[5][0]}
	prCold, err := f.Prove(delCold)
	require.NoError(t, err)
	require.NoError(t, f.Modify(nil, delCold, utreexo.Proof{}))
	_, err = stump.Update(delCold, nil, prCold)
	require.NoError(t, err)
	require.Equal(t, stump.Roots, f.GetRoots())
	chunkLive[0] = []utreexo.Hash{chunkLive[0][0], chunkLive[0][2], chunkLive[0][4]}
	chunkLive[2] = chunkLive[2][:4]
	chunkLive[5] = chunkLive[5][1:]

	require.NoError(t, f.Flush(makeBestHash(2)))
	require.LessOrEqual(t, midCleanCount(f), 4)
	require.NoError(t, f.Close(makeBestHash(2)))

	// Reopen: warmFromRow8OnOpen must stay within 4 clean chunks!
	f2, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	require.LessOrEqual(t, midCleanCount(f2), 4)
	require.True(t, f2.mid.hasEvictions())
	require.True(t, f2.mid.hasTailChunk)
	require.Equal(t, stump.Roots, f2.GetRoots())
	require.NoError(t, f2.sanityCheck())
	verifySample(f2)

	// Crash-rebuild posIndex (delete posindex.dat) with evicted chunks containing
	// 1-leaf inline tiles -> verifies streaming row8_roots.dat rebuild!
	require.NoError(t, f2.Close(makeBestHash(2)))
	require.NoError(t, os.Remove(filepath.Join(dir, posIndexFileName)))

	f3, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	defer func() { _ = f3.Close(makeBestHash(99)) }()
	require.LessOrEqual(t, midCleanCount(f3), 4)
	require.Equal(t, stump.Roots, f3.GetRoots())
	verifySample(f3)

	// Exercise ApplyBatch (proof mode + fast-forward mode) against evicted chunks.
	batchBlocks := []BlockInput{
		{DelHashes: []utreexo.Hash{chunkLive[1][0], chunkLive[3][3]}},
		{DelHashes: []utreexo.Hash{chunkLive[4][0], chunkLive[6][4]}},
	}
	res, err := f3.ApplyBatch(batchBlocks, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)
	for b, br := range res {
		_, err = stump.Update(batchBlocks[b].DelHashes, leavesToHashes(batchBlocks[b].Adds), br.Proof)
		require.NoError(t, err)
		require.Equal(t, stump.Roots, br.Roots)
	}
	chunkLive[1] = chunkLive[1][1:]
	chunkLive[3] = []utreexo.Hash{chunkLive[3][0], chunkLive[3][1], chunkLive[3][2], chunkLive[3][4]}
	chunkLive[4] = chunkLive[4][1:]
	chunkLive[6] = chunkLive[6][:4]

	require.NoError(t, f3.Flush(makeBestHash(3)))
	require.LessOrEqual(t, midCleanCount(f3), 4)

	// Exercise BulkWindow (Pass 2 loadChunkInto bypassing LRU) against evicted chunks.
	sess, err := f3.BeginBulkWindow(BulkOptions{
		GenerateProofs:  true,
		GenerateRoots:   true,
		BlockBucketSize: 2,
	})
	require.NoError(t, err)
	bulkBlocks := []BlockInput{
		{DelHashes: []utreexo.Hash{chunkLive[0][0], chunkLive[7][0]}},
		{DelHashes: []utreexo.Hash{chunkLive[1][1], chunkLive[8][3]}},
	}
	_, err = sess.IngestBatch(bulkBlocks)
	require.NoError(t, err)
	win, err := sess.SealPass1()
	require.NoError(t, err)
	err = win.Execute(func(startBlk, _ int, results []BlockResult) error {
		for i, br := range results {
			blk := startBlk + i
			_, err := stump.Update(bulkBlocks[blk].DelHashes, leavesToHashes(bulkBlocks[blk].Adds), br.Proof)
			if err != nil {
				return err
			}
			require.Equal(t, stump.Roots, br.Roots)
		}
		return nil
	})
	require.NoError(t, err)
	require.Equal(t, stump.Roots, f3.GetRoots())
	require.NoError(t, f3.Flush(makeBestHash(4)))
	require.LessOrEqual(t, midCleanCount(f3), 4)

	// Exercise Undo backward across chunk boundaries into an evicted chunk, and verify
	// that adding new leaves before Flush never resurrects stale truncated disk chunks!
	prevRoots := f3.GetRoots()
	addsAcross := make([]utreexo.Leaf, chunkLeaves+512)
	addsAcross[0] = utreexo.Leaf{Hash: makeTestHash(777001), Remember: true}
	addsAcross[chunkLeaves+10] = utreexo.Leaf{Hash: makeTestHash(777002), Remember: true}
	require.NoError(t, f3.Modify(addsAcross, nil, utreexo.Proof{}))
	require.NoError(t, f3.Flush(makeBestHash(5)))

	// Force chunk 12 (now completed) and chunk 13 to be committed on disk;
	// touch chunks 0..3 so chunks 12..13 are evicted from the 4-chunk LRU!
	for c := 0; c < 4; c++ {
		_, err := f3.mid.getChunk(uint64(c))
		require.NoError(t, err)
	}
	require.Equal(t, 4, midCleanCount(f3))

	// Undo back into evicted chunk 12 (partial tail)!
	require.NoError(t, f3.Undo(make([]utreexo.Hash, len(addsAcross)), utreexo.Proof{}, nil, prevRoots))
	require.Equal(t, prevRoots, f3.GetRoots())

	// Add fresh leaves crossing back into chunk 13 BEFORE Flush: must NOT read stale
	// pre-undo chunk 13 data from row8_roots.dat!
	freshAdds := make([]utreexo.Leaf, chunkLeaves)
	freshAdds[100] = utreexo.Leaf{Hash: makeTestHash(888001), Remember: true}
	require.NoError(t, f3.Modify(freshAdds, nil, utreexo.Proof{}))
	stumpUpdateBatched(t, &stump, nil, freshAdds, utreexo.Proof{})
	require.Equal(t, stump.Roots, f3.GetRoots())
	require.NoError(t, f3.sanityCheck())
}

// TestMidTreeOneLiveTileInline verifies the 1-live-tile inline optimization
// ("tile drop trick"): completed chunks with only 1 surviving tile drop their
// 16 KiB subtree256, consume 0 LRU slots, serve GetLeafPosition/GetHash/Prove
// directly from topTree with 0 disk I/O (including double-inline 1-leaf tiles),
// survive Close/Open, promote lazily on cold disk loads, and handle mutations
// and partial-tail completion via empty trailing leaves cleanly.
func TestMidTreeOneLiveTileInline(t *testing.T) {
	dir := t.TempDir()
	// 4 clean LRU slots.
	const budget = 16 * midChunkMemCost
	f, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)

	stump := utreexo.Stump{}
	type chunkTrack struct {
		surviving []utreexo.Hash
		localTile uint8
	}
	tracks := make([]chunkTrack, 10)

	// Chunks 0..7: start with 2 live tiles each, then delete one tile so each decays
	// to 1 surviving tile (even chunks keep a 1-leaf inline tile -> double inline!;
	// odd chunks keep a 3-leaf tile).
	// Chunks 8..9: keep 3 live tiles each (multi-tile chunks).
	for c := 0; c < 10; c++ {
		var slots [][2]int
		if c < 8 {
			lt := (c*17 + 3) % 256
			dropTile := (lt + 100) % 256
			if c%2 == 0 {
				slots = [][2]int{{lt, 5}, {dropTile, 0}, {dropTile, 1}}
			} else {
				slots = [][2]int{{lt, 0}, {lt, 9}, {lt, 200}, {dropTile, 0}}
			}
			adds, live := makeSparseChunkBlock(uint64(c+1)*10000, slots)
			require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
			stumpUpdateBatched(t, &stump, nil, adds, utreexo.Proof{})

			// Delete dropTile's leaves so chunk c has exactly 1 surviving tile!
			var dels, keep []utreexo.Hash
			if c%2 == 0 {
				keep = live[:1]
				dels = live[1:]
			} else {
				keep = live[:3]
				dels = live[3:]
			}
			pr, err := f.Prove(dels)
			require.NoError(t, err)
			require.NoError(t, f.Modify(nil, dels, utreexo.Proof{}))
			_, err = stump.Update(dels, nil, pr)
			require.NoError(t, err)
			tracks[c] = chunkTrack{surviving: keep, localTile: uint8(lt)}
		} else {
			slots = [][2]int{{0, 0}, {0, 1}, {10, 2}, {200, 3}}
			adds, live := makeSparseChunkBlock(uint64(c+1)*10000, slots)
			require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
			stumpUpdateBatched(t, &stump, nil, adds, utreexo.Proof{})
			tracks[c] = chunkTrack{surviving: live}
		}
	}

	require.Equal(t, stump.Roots, f.GetRoots())
	require.NoError(t, f.Flush(makeBestHash(1)))

	// Chunks 0..7 must ALL be 1-live-tile inline (0 LRU slots!), and only chunks 8..9 in cleanMap!
	require.Equal(t, 8, midInlineCount(f))
	require.Equal(t, 2, midCleanCount(f))
	require.False(t, f.mid.hasEvictions(), "inline chunks must not trigger LRU evictions")
	for c := 0; c < 8; c++ {
		lt, ok := midIsInline(f, uint64(c))
		require.True(t, ok, "chunk %d should be inline", c)
		require.Equal(t, tracks[c].localTile, lt)
	}

	// Verify GetLeafPosition, GetHash, and Prove/Verify on all inline + multi-tile chunks
	// without allocating any new cleanMap LRU entries.
	checkAll := func(cur *Forest) {
		t.Helper()
		var allLive []utreexo.Hash
		for c := 0; c < 10; c++ {
			for _, h := range tracks[c].surviving {
				pos, ok := cur.GetLeafPosition(h)
				require.True(t, ok, "chunk %d leaf missing", c)
				require.Equal(t, h, cur.GetHash(pos), "chunk %d GetHash mismatch", c)
				allLive = append(allLive, h)
			}
		}
		pr, err := cur.Prove(allLive)
		require.NoError(t, err)
		require.NoError(t, cur.Verify(allLive, pr, false))
		require.Equal(t, 2, midCleanCount(cur), "reading inline chunks must not pollute LRU")
		require.NoError(t, cur.sanityCheck())
	}
	checkAll(f)

	// Reopen: warmFromRow8OnOpen must inline chunks 0..7 directly and keep cleanMap == 2.
	require.NoError(t, f.Close(makeBestHash(1)))
	f2, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(4))
	require.NoError(t, err)
	require.Equal(t, 8, midInlineCount(f2))
	require.Equal(t, 2, midCleanCount(f2))
	require.Equal(t, stump.Roots, f2.GetRoots())
	checkAll(f2)

	// Delete the sole surviving leaf in inline chunk 0 -> chunk 0 empties completely,
	// then Undo resurrects it cleanly!
	rootsBeforeEmpty := f2.GetRoots()
	delLast := tracks[0].surviving
	prLast, err := f2.Prove(delLast)
	require.NoError(t, err)
	require.NoError(t, f2.Modify(nil, delLast, utreexo.Proof{}))
	stumpAfterEmpty := utreexo.Stump{
		Roots:     append([]utreexo.Hash(nil), stump.Roots...),
		NumLeaves: stump.NumLeaves,
	}
	_, err = stumpAfterEmpty.Update(delLast, nil, prLast)
	require.NoError(t, err)
	require.Equal(t, stumpAfterEmpty.Roots, f2.GetRoots())
	ch0, err := f2.mid.getChunk(0)
	require.NoError(t, err)
	require.Nil(t, ch0)

	require.NoError(t, f2.Flush(makeBestHash(2)))
	_, stillInline := midIsInline(f2, 0)
	require.False(t, stillInline)
	require.Equal(t, 7, midInlineCount(f2))

	// Undo empties->resurrects chunk 0!
	require.NoError(t, f2.Undo(nil, utreexo.Proof{}, delLast, rootsBeforeEmpty))
	require.Equal(t, rootsBeforeEmpty, f2.GetRoots())
	require.NoError(t, f2.Flush(makeBestHash(3)))
	lt0, ok0 := midIsInline(f2, 0)
	require.True(t, ok0, "restored 1-live-tile chunk 0 should inline again on Flush")
	require.Equal(t, tracks[0].localTile, lt0)

	// Test completing a pinned partial tail chunk via empty trailing leaves
	// (chunk 10 stays out of m.dirty when empty tiles finish it -> commitFlushed
	// must promote tailChunk into inlineTile[10]!).
	partAdds := make([]utreexo.Leaf, 512)
	hTail := makeTestHash(555001)
	partAdds[7] = utreexo.Leaf{Hash: hTail, Remember: true}
	require.NoError(t, f2.Modify(partAdds, nil, utreexo.Proof{}))
	stumpUpdateBatched(t, &stump, nil, partAdds, utreexo.Proof{})
	require.NoError(t, f2.Flush(makeBestHash(4)))
	require.True(t, f2.mid.hasTailChunk)
	require.Equal(t, uint64(10), f2.mid.tailChunkID)

	// Complete chunk 10 with all-empty leaves!
	emptyFill := make([]utreexo.Leaf, chunkLeaves-512)
	require.NoError(t, f2.Modify(emptyFill, nil, utreexo.Proof{}))
	stumpUpdateBatched(t, &stump, nil, emptyFill, utreexo.Proof{})
	require.Equal(t, stump.Roots, f2.GetRoots())
	require.NoError(t, f2.Flush(makeBestHash(5)))
	require.False(t, f2.mid.hasTailChunk)
	lt10, ok10 := midIsInline(f2, 10)
	require.True(t, ok10, "tailChunk completed with empty tiles should promote to inlineTile[10]")
	require.Equal(t, uint8(0), lt10)
	posTail, okTail := f2.GetLeafPosition(hTail)
	require.True(t, okTail)
	require.Equal(t, hTail, f2.GetHash(posTail))

	// Cold disk discovery of a 1-live-tile inline chunk: add 6 more multi-tile chunks
	// and reopen with maxCleanChunks=2 so chunk 0 is not warmed on Open; getChunk(0)
	// must lazily promote chunk 0 to inlineTile without taking an LRU slot.
	for c := 11; c < 17; c++ {
		adds, _ := makeSparseChunkBlock(uint64(c+1)*10000, [][2]int{{0, 0}, {50, 1}, {100, 2}})
		require.NoError(t, f2.Modify(adds, nil, utreexo.Proof{}))
	}
	require.NoError(t, f2.Close(makeBestHash(6)))

	f3, err := Open(dir, WithMaxCacheMemory(8*midChunkMemCost), WithWorkers(4)) // maxCleanChunks = 2
	require.NoError(t, err)
	defer func() { _ = f3.Close(makeBestHash(6)) }()
	require.Equal(t, 2, f3.mid.maxCleanChunks)
	require.Equal(t, 2, midCleanCount(f3))
	_, preInline := midIsInline(f3, 0)
	require.False(t, preInline, "chunk 0 should not be eagerly scanned past 2-chunk warm limit")

	// Touching chunk 0 via Prove/getChunk discovers it is 1-live-tile and promotes it to inlineTile!
	pr0, err := f3.Prove(tracks[0].surviving)
	require.NoError(t, err)
	require.NoError(t, f3.Verify(tracks[0].surviving, pr0, false))
	lt0Cold, ok0Cold := midIsInline(f3, 0)
	require.True(t, ok0Cold, "cold disk load of 1-live-tile chunk should promote to inlineTile")
	require.Equal(t, tracks[0].localTile, lt0Cold)
	require.Equal(t, 2, midCleanCount(f3))
}

// TestMidTreeConcurrentReadersLRU hammers concurrent GetHash, GetLeafPosition,
// Prove, and GetRoots goroutines against a tiny 2-chunk LRU cap under -race.
func TestMidTreeConcurrentReadersLRU(t *testing.T) {
	dir := t.TempDir()
	// 2 clean LRU chunks max!
	f, err := Open(dir, WithMaxCacheMemory(8*midChunkMemCost), WithWorkers(4))
	require.NoError(t, err)
	defer func() { _ = f.Close(makeBestHash(1)) }()
	require.Equal(t, 2, f.mid.maxCleanChunks)

	var allLive []utreexo.Hash
	for c := 0; c < 12; c++ {
		var slots [][2]int
		if c < 4 {
			slots = [][2]int{{c * 11, 3}} // 1-tile inline chunk (double inline)
		} else {
			slots = [][2]int{{0, 0}, {0, 1}, {10, 5}, {200, 9}} // multi-tile chunk
		}
		adds, live := makeSparseChunkBlock(uint64(c+1)*5000, slots)
		require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
		allLive = append(allLive, live...)
	}
	require.NoError(t, f.Flush(makeBestHash(1)))
	require.Equal(t, 2, midCleanCount(f))
	require.Equal(t, 4, midInlineCount(f))

	wantRoots := f.GetRoots()
	var wg sync.WaitGroup
	errCh := make(chan error, 8)
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(seed int64) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(seed))
			for iter := 0; iter < 80; iter++ {
				h := allLive[rng.Intn(len(allLive))]
				pos, ok := f.GetLeafPosition(h)
				if !ok {
					errCh <- fmt.Errorf("missing leaf %x", h[:8])
					return
				}
				if got := f.GetHash(pos); got != h {
					errCh <- fmt.Errorf("GetHash mismatch at %d", pos)
					return
				}
				if iter%8 == 0 {
					t1 := allLive[rng.Intn(len(allLive))]
					t2 := allLive[rng.Intn(len(allLive))]
					dels := []utreexo.Hash{t1}
					if t2 != t1 {
						dels = append(dels, t2)
					}
					pr, err := f.Prove(dels)
					if err != nil {
						errCh <- err
						return
					}
					if err := f.Verify(dels, pr, false); err != nil {
						errCh <- err
						return
					}
				}
				if len(f.GetRoots()) != len(wantRoots) {
					errCh <- fmt.Errorf("root count mismatch")
					return
				}
			}
		}(int64(100 + g))
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		require.NoError(t, err)
	}
	require.LessOrEqual(t, midCleanCount(f), 2)
}

// TestMidTreeFaultInjectionCrashRecovery verifies crash-safety across all Flush
// fault boundaries when midTree is heavily evicted (2-chunk LRU cap) and after
// Undo shrinks committed chunks.
func TestMidTreeFaultInjectionCrashRecovery(t *testing.T) {
	stages := []string{
		"after_step1_segments",
		"mid_step2_wal",
		"after_step2_wal",
		"mid_step3_apply",
		"after_step3_apply",
		"after_step4_superblock",
	}

	for _, stage := range stages {
		t.Run(stage, func(t *testing.T) {
			dir := t.TempDir()
			const budget = 8 * midChunkMemCost // 2 clean chunks
			f, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(2))
			require.NoError(t, err)

			var live []utreexo.Hash
			for c := 0; c < 6; c++ {
				adds, hs := makeSparseChunkBlock(uint64(c+1)*2000, [][2]int{{0, 0}, {5, 1}, {100, 2}})
				require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
				live = append(live, hs...)
			}
			require.NoError(t, f.Flush(makeBestHash(1)))
			rootsGen1 := f.GetRoots()
			numGen1 := f.GetNumLeaves()

			// Mutate evicted chunk 0 + add chunk 6, then inject a crash at `stage`.
			delTarget := []utreexo.Hash{live[0]}
			adds6, hs6 := makeSparseChunkBlock(99000, [][2]int{{0, 0}, {20, 1}})
			require.NoError(t, f.Modify(adds6, delTarget, utreexo.Proof{}))
			rootsGen2 := f.GetRoots()
			numGen2 := f.GetNumLeaves()

			f.faultHook = func(s string) error {
				if s == stage {
					return fmt.Errorf("injected fault at %s", s)
				}
				return nil
			}
			err = f.Flush(makeBestHash(2))
			require.Error(t, err)

			// Even after an injected mid-flush failure, the in-RAM Forest must stay
			// readable and consistent (dirty chunks were not dropped prematurely).
			require.Equal(t, rootsGen2, f.GetRoots())
			prLive, err := f.Prove([]utreexo.Hash{live[1], hs6[0]})
			require.NoError(t, err)
			require.NoError(t, f.Verify([]utreexo.Hash{live[1], hs6[0]}, prLive, false))
			require.NoError(t, f.closeHandlesOnly())

			// Reopen and verify exact atomic recovery!
			rf, err := Open(dir, WithMaxCacheMemory(budget), WithWorkers(2))
			require.NoError(t, err)
			defer func() { _ = rf.Close(makeBestHash(99)) }()
			require.LessOrEqual(t, midCleanCount(rf), 2)
			require.NoError(t, rf.sanityCheck())

			if stage == "after_step1_segments" || stage == "mid_step2_wal" {
				require.Equal(t, numGen1, rf.GetNumLeaves())
				require.Equal(t, rootsGen1, rf.GetRoots())
			} else {
				require.Equal(t, numGen2, rf.GetNumLeaves())
				require.Equal(t, rootsGen2, rf.GetRoots())
			}
		})
	}
}
