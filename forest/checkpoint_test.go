package forest

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"math/rand"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

var errInjectedCrash = errors.New("injected crash")

func makeBestHash(tag uint64) [32]byte {
	var b [8]byte
	binary.LittleEndian.PutUint64(b[:], tag)
	return sha256.Sum256(b[:])
}

func TestOpenRejectsLegacyForestDirectory(t *testing.T) {
	for _, legacyFile := range []string{"forest_data.dat", "forest_meta.dat", "forest_journal.dat"} {
		dir := t.TempDir()
		require.NoError(t, os.WriteFile(filepath.Join(dir, legacyFile), []byte("legacy"), 0o600))
		_, err := Open(dir)
		require.Error(t, err, "expected error for legacy file %s", legacyFile)
		require.Contains(t, err.Error(), "clean resync")
	}
}

// TestDiskPersistenceInlineTilesAndCrashRebuild exercises:
//   - multi-flush persistence with ApplyBatch and Modify
//   - full 1-leaf inline tiles (stored in tileDir with 0 disk I/O)
//   - uncompacted stale overwritten records in the same hot segment
//   - partial tail tile persistence
//   - clean Close + fast posindex.dat reload
//   - unclean crash rebuild (after deleting posindex.dat!) verifying exact roots,
//     LiveCount, Prove/Verify, GetHash, GetLeafPosition, TTLs, and genesis Undo!
func TestDiskPersistenceInlineTilesAndCrashRebuild(t *testing.T) {
	dir := t.TempDir()
	f, err := Open(dir, WithMaxCacheMemory(8<<20), WithWorkers(4))
	require.NoError(t, err)

	// Build a chain spanning 5 full tiles (1280 leaves) + 37 partial tail leaves = 1317 leaves.
	// Tile 0: delete 255 of 256 leaves -> becomes a FULL 1-LEAF INLINE TILE!
	// Tile 1: delete all 256 leaves -> becomes an EMPTY TILE!
	// Tile 2: delete 100 leaves in gen 1, then delete 50 more in gen 2 -> leaves STALE record in hot_seg_0!
	// Tile 3, 4: multi-leaf tiles; Tile 5: partial tail tile (37 leaves).
	var history []recordedBlock
	var live []utreexo.Hash
	nextSeed := uint64(1)

	recordApply := func(adds []utreexo.Leaf, dels []utreexo.Hash) {
		t.Helper()
		rootsBefore := append([]utreexo.Hash(nil), f.GetRoots()...)
		leavesBefore := f.GetNumLeaves()
		pr, err := f.Prove(dels)
		require.NoError(t, err)
		ttls, err := f.ModifyAndReturnTTLs(adds, dels, utreexo.Proof{})
		require.NoError(t, err)
		history = append(history, recordedBlock{
			adds:         adds,
			delHashes:    dels,
			proof:        pr,
			expectedTTLs: ttls,
			rootsBefore:  rootsBefore,
			leavesBefore: leavesBefore,
			rootsAfter:   append([]utreexo.Hash(nil), f.GetRoots()...),
			leavesAfter:  f.GetNumLeaves(),
		})
	}

	// Block 0: add 1317 leaves across 5 full tiles + 37 tail leaves.
	allAdds := makeSeqLeaves(nextSeed-1, 1317)
	nextSeed += 1317
	recordApply(allAdds, nil)
	for _, l := range allAdds {
		live = append(live, l.Hash)
	}

	// Flush gen 1 so tile 0..4 are written to hot_seg_0.
	h1 := makeBestHash(1)
	require.NoError(t, f.Flush(h1))
	gotHash, err := f.ReadConsistencyHash()
	require.NoError(t, err)
	require.Equal(t, h1, gotHash)

	// Block 1: reduce tile 0 to 1 leaf (index 173 survives!), empty tile 1 completely,
	// delete 100 leaves in tile 2, and delete 5 leaves in partial tail tile 5!
	var b1Dels []utreexo.Hash
	for i := 0; i < 256; i++ {
		if i != 173 {
			b1Dels = append(b1Dels, allAdds[i].Hash)
		}
	}
	for i := 256; i < 512; i++ {
		b1Dels = append(b1Dels, allAdds[i].Hash)
	}
	for i := 512; i < 612; i++ {
		b1Dels = append(b1Dels, allAdds[i].Hash)
	}
	for i := 1280; i < 1285; i++ {
		b1Dels = append(b1Dels, allAdds[i].Hash)
	}
	recordApply(nil, b1Dels)

	h2 := makeBestHash(2)
	require.NoError(t, f.Flush(h2))

	// Confirm tile 0 is inline 1-leaf, tile 1 is empty (0), and tile 2 is multi-leaf!
	local0, isInline0 := f.tiles.isInlineOneLeaf(0)
	require.True(t, isInline0, "tile 0 must be inline 1-leaf")
	require.Equal(t, uint8(173), local0)
	require.Equal(t, uint64(0), f.tiles.tileDir[1], "tile 1 must be empty in tileDir")
	require.False(t, isInlineDirEntry(f.tiles.tileDir[2]))

	// Block 2: delete 50 more leaves from tile 2 (creating a 2nd stale version in hot_seg_0)
	// + add 10 new leaves (including 2 empty leaves).
	b2Dels := make([]utreexo.Hash, 50)
	for i := 0; i < 50; i++ {
		b2Dels[i] = allAdds[612+i].Hash
	}
	b2Adds := makeSeqLeaves(nextSeed-1, 10)
	b2Adds[3].Hash = utreexo.Hash{}
	b2Adds[7].Hash = utreexo.Hash{}
	recordApply(b2Adds, b2Dels)

	// Build exact expected live set.
	delSet := make(map[utreexo.Hash]struct{}, len(b1Dels)+len(b2Dels))
	for _, h := range b1Dels {
		delSet[h] = struct{}{}
	}
	for _, h := range b2Dels {
		delSet[h] = struct{}{}
	}
	expectedLive := make([]utreexo.Hash, 0)
	for _, h := range live {
		if _, dead := delSet[h]; !dead {
			expectedLive = append(expectedLive, h)
		}
	}
	for _, l := range b2Adds {
		if l.Hash != emptyHash {
			expectedLive = append(expectedLive, l.Hash)
		}
	}

	expectedRoots := append([]utreexo.Hash(nil), f.GetRoots()...)
	expectedNumLeaves := f.GetNumLeaves()
	h3 := makeBestHash(3)

	// Clean Close (writes posindex.dat snapshot).
	require.NoError(t, f.Close(h3))

	// --- Subtest A: Fast reopen from posindex.dat snapshot ---
	verifyReopened := func(t *testing.T, rf *Forest) {
		t.Helper()
		ch, err := rf.ReadConsistencyHash()
		require.NoError(t, err)
		require.Equal(t, h3, ch)
		require.Equal(t, expectedNumLeaves, rf.GetNumLeaves())
		require.Equal(t, expectedRoots, rf.GetRoots())
		require.Equal(t, uint64(len(expectedLive)), rf.posIdx.LiveCount())

		// Verify inline 1-leaf tile 0 leaf, multi-leaf tile 2 leaf, and tail leaf!
		probe := []utreexo.Hash{
			allAdds[173].Hash,  // inline 1-leaf tile 0!
			allAdds[700].Hash,  // multi-leaf tile 2 (with stale earlier records in segment!)
			allAdds[1300].Hash, // tail tile 5
			b2Adds[0].Hash,     // newly added tail leaf
		}
		pr, err := rf.Prove(probe)
		require.NoError(t, err)
		require.NoError(t, rf.Verify(probe, pr, false))

		for _, h := range probe {
			pos, ok := rf.GetLeafPosition(h)
			require.True(t, ok)
			require.Equal(t, h, rf.GetHash(pos))
		}
		// Stale/deleted leaves MUST NOT exist!
		for _, dead := range []utreexo.Hash{allAdds[0].Hash, allAdds[300].Hash, allAdds[615].Hash, allAdds[1280].Hash} {
			_, ok := rf.GetLeafPosition(dead)
			require.False(t, ok, "stale/deleted leaf must not reappear after reopen")
		}
	}

	fFast, err := Open(dir, WithMaxCacheMemory(8<<20), WithWorkers(4))
	require.NoError(t, err)
	verifyReopened(t, fFast)
	require.NoError(t, fFast.Close(h3))

	// --- Subtest B: Delete posindex.dat to force full parallel crash rebuild! ---
	require.NoError(t, os.Remove(filepath.Join(dir, posIndexFileName)))
	fRebuilt, err := Open(dir, WithMaxCacheMemory(8<<20), WithWorkers(4))
	require.NoError(t, err)
	verifyReopened(t, fRebuilt)

	// Verify addIndex reconstruction via ModifyAndReturnTTLs on rebuilt forest,
	// then Undo ALL blocks back to genesis from on-disk undo_seg_*.dat!
	testDel := []utreexo.Hash{allAdds[173].Hash, b2Adds[2].Hash}
	ttls, err := fRebuilt.ModifyAndReturnTTLs(nil, testDel, utreexo.Proof{})
	require.NoError(t, err)
	require.Equal(t, []int32{173, 2}, ttls, "rebuilt addIndexes must match original block creation indexes")

	// Undo our testDel block, then Undo blocks 2, 1, 0 back to genesis!
	require.NoError(t, fRebuilt.Undo(nil, utreexo.Proof{}, testDel, expectedRoots))
	for b := len(history) - 1; b >= 0; b-- {
		hb := history[b]
		err := fRebuilt.Undo(make([]utreexo.Hash, len(hb.adds)), hb.proof, hb.delHashes, hb.rootsBefore)
		require.NoError(t, err, "disk Undo failed at blk %d", b)
		require.Equal(t, hb.leavesBefore, fRebuilt.GetNumLeaves())
		if len(hb.rootsBefore) == 0 {
			require.Empty(t, fRebuilt.GetRoots())
		} else {
			require.Equal(t, hb.rootsBefore, fRebuilt.GetRoots())
		}
	}
	require.Zero(t, fRebuilt.GetNumLeaves())
	require.Zero(t, fRebuilt.posIdx.LiveCount())
	require.NoError(t, fRebuilt.Close(makeBestHash(99)))
}

// TestFlushCrashRecoveryAllStages deterministically simulates a process crash
// at EVERY SINGLE Flush boundary:
//   - after_step1_segments  -> recovers prevGen
//   - mid_step2_wal         -> ignores corrupt WAL, recovers prevGen
//   - after_step2_wal       -> replays valid WAL, recovers newGen
//   - mid_step3_apply       -> replays valid WAL idempotently, recovers newGen
//   - after_step3_apply     -> replays valid WAL, commits superblock, recovers newGen
//   - after_step4_superblock-> recovers newGen & cleans up WAL / orphan dead segments
//
// Tested across THREE scenarios:
//  1. First commit (gen 0 -> gen 1)
//  2. Normal forward commit (gen 1 -> gen 2)
//  3. Undo -> Modify -> Flush reorg commit (Step-1 undo safety!)
func TestFlushCrashRecoveryAllStages(t *testing.T) {
	type crashCase struct {
		stage        string
		expectNewGen bool
	}
	cases := []crashCase{
		{"after_step1_segments", false},
		{"mid_step2_wal", false},
		{"after_step2_wal", true},
		{"mid_step3_apply", true},
		{"after_step3_apply", true},
		{"after_step4_superblock", true},
	}

	// Scenario 1: First Flush (gen 0 -> gen 1).
	for _, tc := range cases {
		t.Run("first_flush_"+tc.stage, func(t *testing.T) {
			dir := t.TempDir()
			f, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(2))
			require.NoError(t, err)

			adds := makeSeqLeaves(0, 600)
			require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
			newRoots := append([]utreexo.Hash(nil), f.GetRoots()...)
			h1 := makeBestHash(101)

			f.faultHook = func(stage string) error {
				if stage == tc.stage {
					return errInjectedCrash
				}
				return nil
			}
			err = f.Flush(h1)
			require.ErrorIs(t, err, errInjectedCrash)
			require.NoError(t, f.closeHandlesOnly())

			// Reopen after crash (without posindex.dat -> full crash recovery!).
			rf, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(2))
			require.NoError(t, err)
			defer func() { _ = rf.Close(makeBestHash(999)) }()

			gotHash, err := rf.ReadConsistencyHash()
			require.NoError(t, err)
			if tc.expectNewGen {
				require.Equal(t, h1, gotHash)
				require.Equal(t, uint64(600), rf.GetNumLeaves())
				require.Equal(t, newRoots, rf.GetRoots())
				pr, err := rf.Prove([]utreexo.Hash{adds[0].Hash, adds[599].Hash})
				require.NoError(t, err)
				require.NoError(t, rf.Verify([]utreexo.Hash{adds[0].Hash, adds[599].Hash}, pr, false))
			} else {
				require.Equal(t, [32]byte{}, gotHash)
				require.Equal(t, uint64(0), rf.GetNumLeaves())
				require.Empty(t, rf.GetRoots())
			}
		})
	}

	// Scenario 2 & 3: Normal forward Flush AND Reorg (Undo -> Modify -> Flush) across all 6 stages!
	for _, reorg := range []bool{false, true} {
		prefix := "forward_"
		if reorg {
			prefix = "reorg_undo_modify_"
		}
		for _, tc := range cases {
			t.Run(prefix+tc.stage, func(t *testing.T) {
				dir := t.TempDir()
				f, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(2))
				require.NoError(t, err)

				// Commit gen 1: 4 blocks totaling 700 leaves with deletions.
				b0 := makeSeqLeaves(0, 300)
				require.NoError(t, f.Modify(b0, nil, utreexo.Proof{}))
				rootsAfterB0 := append([]utreexo.Hash(nil), f.GetRoots()...)

				b1Adds := makeSeqLeaves(300, 150)
				b1Dels := []utreexo.Hash{b0[10].Hash, b0[255].Hash}
				require.NoError(t, f.Modify(b1Adds, b1Dels, utreexo.Proof{}))
				rootsAfterB1 := append([]utreexo.Hash(nil), f.GetRoots()...)

				b2Adds := makeSeqLeaves(450, 150)
				b2Dels := []utreexo.Hash{b0[50].Hash, b1Adds[20].Hash}
				require.NoError(t, f.Modify(b2Adds, b2Dels, utreexo.Proof{}))
				rootsAfterB2 := append([]utreexo.Hash(nil), f.GetRoots()...)

				b3Adds := makeSeqLeaves(600, 100)
				b3Dels := []utreexo.Hash{b0[100].Hash, b2Adds[10].Hash}
				require.NoError(t, f.Modify(b3Adds, b3Dels, utreexo.Proof{}))

				prevHash := makeBestHash(1)
				prevRoots := append([]utreexo.Hash(nil), f.GetRoots()...)
				prevLeaves := f.GetNumLeaves()
				require.NoError(t, f.Flush(prevHash))

				// Prepare gen 2 mutation (either forward or Undo 2 blocks + new fork blocks!).
				var newAddsFork []utreexo.Leaf
				var newDelsFork []utreexo.Hash
				if reorg {
					require.NoError(t, f.Undo(make([]utreexo.Hash, len(b3Adds)), utreexo.Proof{}, b3Dels, rootsAfterB2))
					require.NoError(t, f.Undo(make([]utreexo.Hash, len(b2Adds)), utreexo.Proof{}, b2Dels, rootsAfterB1))
					newAddsFork = makeSeqLeaves(10000, 220)
					newDelsFork = []utreexo.Hash{b0[50].Hash, b1Adds[5].Hash}
					require.NoError(t, f.Modify(newAddsFork, newDelsFork, utreexo.Proof{}))
				} else {
					newAddsFork = makeSeqLeaves(10000, 220)
					newDelsFork = []utreexo.Hash{b0[120].Hash, b3Adds[5].Hash}
					require.NoError(t, f.Modify(newAddsFork, newDelsFork, utreexo.Proof{}))
				}

				newHash := makeBestHash(2)
				newRoots := append([]utreexo.Hash(nil), f.GetRoots()...)
				newLeaves := f.GetNumLeaves()

				// Inject crash at tc.stage during gen 2 Flush!
				f.faultHook = func(stage string) error {
					if stage == tc.stage {
						return errInjectedCrash
					}
					return nil
				}
				err = f.Flush(newHash)
				require.ErrorIs(t, err, errInjectedCrash)
				require.NoError(t, f.closeHandlesOnly())

				// Reopen after crash and verify EXACT committed state AND undo log integrity!
				rf, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(2))
				require.NoError(t, err)
				defer func() { _ = rf.Close(makeBestHash(999)) }()

				gotHash, err := rf.ReadConsistencyHash()
				require.NoError(t, err)
				if tc.expectNewGen {
					require.Equal(t, newHash, gotHash)
					require.Equal(t, newLeaves, rf.GetNumLeaves())
					require.Equal(t, newRoots, rf.GetRoots())
					pr, err := rf.Prove([]utreexo.Hash{newAddsFork[0].Hash, newAddsFork[len(newAddsFork)-1].Hash})
					require.NoError(t, err)
					require.NoError(t, rf.Verify([]utreexo.Hash{newAddsFork[0].Hash, newAddsFork[len(newAddsFork)-1].Hash}, pr, false))
					// Also verify Undo works on the recovered gen 2 state!
					if reorg {
						require.NoError(t, rf.Undo(make([]utreexo.Hash, len(newAddsFork)), utreexo.Proof{}, newDelsFork, rootsAfterB1))
						require.Equal(t, rootsAfterB1, rf.GetRoots())
						require.NoError(t, rf.Undo(make([]utreexo.Hash, len(b1Adds)), utreexo.Proof{}, b1Dels, rootsAfterB0))
						require.Equal(t, rootsAfterB0, rf.GetRoots())
					}
				} else {
					// Must recover prevGen 100% intact, INCLUDING prevGen's committed undo records!
					require.Equal(t, prevHash, gotHash)
					require.Equal(t, prevLeaves, rf.GetNumLeaves())
					require.Equal(t, prevRoots, rf.GetRoots())
					pr, err := rf.Prove([]utreexo.Hash{b0[0].Hash, b3Adds[len(b3Adds)-1].Hash})
					require.NoError(t, err)
					require.NoError(t, rf.Verify([]utreexo.Hash{b0[0].Hash, b3Adds[len(b3Adds)-1].Hash}, pr, false))
					// Prove Step-1 safety: prevGen's undo log was NOT overwritten by reorg!
					require.NoError(t, rf.Undo(make([]utreexo.Hash, len(b3Adds)), utreexo.Proof{}, b3Dels, rootsAfterB2))
					require.Equal(t, rootsAfterB2, rf.GetRoots())
					require.NoError(t, rf.Undo(make([]utreexo.Hash, len(b2Adds)), utreexo.Proof{}, b2Dels, rootsAfterB1))
					require.Equal(t, rootsAfterB1, rf.GetRoots())
				}
			})
		}
	}
}

// TestGenerationalCompactionBoundedDiskAndStep5Crash verifies:
//   - sustained churn rolls multiple hot segments, compacts sparse closed hot
//     segments, promotes surviving tiles into cold_seg_*.dat, and deletes dead
//     segments so total tile-segment disk usage stays strictly bounded.
//   - a crash right after Step 4 (before Step 5 dead-segment unlink) cleanly
//     unlinks orphan dead segments on reopen and preserves exact state!
func TestGenerationalCompactionBoundedDiskAndStep5Crash(t *testing.T) {
	dir := t.TempDir()
	rng := rand.New(rand.NewSource(777))

	f, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(4))
	require.NoError(t, err)
	// Use a small 32 KiB roll size so compaction exercises many hot/cold segments quickly.
	f.tiles.segRollSize = 32 << 10

	var live []utreexo.Hash
	nextSeed := uint64(1)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	// Run 25 flushes of heavy churn: add 1024 leaves and delete ~960 old leaves each flush,
	// keeping live set small (~1,500 leaves) across >25,000 historical leaves!
	for round := 0; round < 25; round++ {
		var blocks []BlockInput
		for b := 0; b < 4; b++ {
			var dels []utreexo.Hash
			if len(live) > 600 {
				numDels := min(len(live)-400, 240)
				for d := 0; d < numDels; d++ {
					// Delete oldest leaves with high probability so early hot segments become sparse!
					var k int
					if rng.Intn(100) < 80 {
						k = rng.Intn(min(len(live), 400))
					} else {
						k = rng.Intn(len(live))
					}
					dels = append(dels, live[k])
					live[k] = live[len(live)-1]
					live = live[:len(live)-1]
				}
			}
			adds := makeSeqLeaves(nextSeed-1, 256)
			nextSeed += 256
			for _, l := range adds {
				live = append(live, l.Hash)
			}
			blocks = append(blocks, BlockInput{Adds: adds, DelHashes: dels})
		}

		res, err := f.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
		require.NoError(t, err)
		for i, blk := range blocks {
			addHashes := make([]utreexo.Hash, len(blk.Adds))
			for j, a := range blk.Adds {
				addHashes[j] = a.Hash
			}
			_, err := stump.Update(blk.DelHashes, addHashes, res[i].Proof)
			require.NoError(t, err)
			require.Equal(t, stump.Roots, res[i].Roots)
		}

		// On round 23, inject a Step-5 crash (after superblock commit, BEFORE dead-segment unlink!).
		if round == 23 {
			f.faultHook = func(stage string) error {
				if stage == "after_step4_superblock" {
					return errInjectedCrash
				}
				return nil
			}
			err := f.Flush(makeBestHash(uint64(round + 1)))
			require.ErrorIs(t, err, errInjectedCrash)
			require.NoError(t, f.closeHandlesOnly())

			// Reopen without posindex.dat -> must recover exact state AND unlink orphan dead segments!
			f, err = Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(4))
			require.NoError(t, err)
			f.tiles.segRollSize = 32 << 10
			require.Equal(t, stump.Roots, f.GetRoots())
			require.Equal(t, uint64(len(live)), f.posIdx.LiveCount())
			continue
		}

		require.NoError(t, f.Flush(makeBestHash(uint64(round+1))))
	}

	// Inspect disk segments: cold segments must exist (survivors promoted from hot -> cold!),
	// and total live segment bytes must be bounded (far smaller than the ~800 KB+ of uncompacted churn!).
	entries, err := os.ReadDir(dir)
	require.NoError(t, err)
	var hotCount, coldCount int
	var totalSegBytes int64
	for _, de := range entries {
		k, ok := parseTileSegName(de.Name())
		if !ok {
			continue
		}
		info, err := de.Info()
		require.NoError(t, err)
		totalSegBytes += info.Size()
		if k.isCold {
			coldCount++
		} else {
			hotCount++
		}
	}
	require.Greater(t, coldCount, 0, "compaction must promote survivors from hot to cold segments")
	// Live set is ~2,000 leaves (~64 KB raw); bounded with GC headroom well under 300 KB.
	require.Less(t, totalSegBytes, int64(350<<10),
		"compaction must bound tile segment disk usage (got %d bytes across %d hot, %d cold)",
		totalSegBytes, hotCount, coldCount)

	// Final full verification after deleting posindex.dat and reopening!
	expectedRoots := append([]utreexo.Hash(nil), f.GetRoots()...)
	require.NoError(t, f.Close(makeBestHash(100)))
	require.NoError(t, os.Remove(filepath.Join(dir, posIndexFileName)))

	rf, err := Open(dir, WithMaxCacheMemory(4<<20), WithWorkers(4))
	require.NoError(t, err)
	defer func() { _ = rf.Close(makeBestHash(100)) }()

	require.Equal(t, expectedRoots, rf.GetRoots())
	require.Equal(t, uint64(len(live)), rf.posIdx.LiveCount())

	// Prove a batch spanning both promoted cold tiles and hot tiles via ApplyBatch prefetch!
	probe := live[:min(len(live), 40)]
	pr, err := rf.Prove(probe)
	require.NoError(t, err)
	require.NoError(t, rf.Verify(probe, pr, false))
}

func TestFlushNeededAtomicConcurrent(t *testing.T) {
	dir := t.TempDir()
	// Small threshold (16 KiB / 2 = 8 KiB) so FlushNeeded trips quickly.
	f, err := Open(dir, WithMaxCacheMemory(16<<10), WithWorkers(4))
	require.NoError(t, err)
	defer func() { _ = f.Close(makeBestHash(999)) }()

	require.False(t, f.FlushNeeded(), "fresh forest should not need flush")

	// Poll FlushNeeded() continuously from another goroutine while ApplyBatch,
	// Modify, Undo, and Flush run under -race.
	stopPoll := make(chan struct{})
	pollDone := make(chan struct{})
	go func() {
		defer close(pollDone)
		for {
			select {
			case <-stopPoll:
				return
			default:
				_ = f.FlushNeeded()
			}
		}
	}()

	var seq uint64
	makeLeaves := func(n int) []utreexo.Leaf {
		out := make([]utreexo.Leaf, n)
		for i := range out {
			seq++
			out[i] = utreexo.Leaf{Hash: makeTestHash(seq)}
		}
		return out
	}

	// Apply enough full tiles to exceed the 8 KiB dirty threshold.
	blocks := make([]BlockInput, 4)
	for i := range blocks {
		blocks[i] = BlockInput{Adds: makeLeaves(256)}
	}
	_, err = f.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
	require.NoError(t, err)
	require.True(t, f.FlushNeeded(), "FlushNeeded must be true once dirty bytes exceed threshold")

	// Flush must reset pending dirty + undo bytes to zero.
	require.NoError(t, f.Flush(makeBestHash(1)))
	require.False(t, f.FlushNeeded(), "FlushNeeded must reset to false after Flush")

	// Verify Undo decrements pending dirty + undo bytes accurately.
	prevRoots := f.GetRoots()
	adds := makeLeaves(512) // 2 full tiles (~16 KiB > 8 KiB threshold)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
	require.True(t, f.FlushNeeded())

	addHashes := make([]utreexo.Hash, len(adds))
	for i, a := range adds {
		addHashes[i] = a.Hash
	}
	require.NoError(t, f.Undo(addHashes, utreexo.Proof{}, nil, prevRoots))
	require.False(t, f.FlushNeeded(), "Undo of uncommitted tiles must lower FlushNeeded back below threshold")

	close(stopPoll)
	<-pollDone
}
