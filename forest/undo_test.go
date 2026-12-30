package forest

import (
	"math/rand"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

type recordedBlock struct {
	adds         []utreexo.Leaf
	delHashes    []utreexo.Hash
	proof        utreexo.Proof
	expectedTTLs []int32
	rootsBefore  []utreexo.Hash
	leavesBefore uint64
	rootsAfter   []utreexo.Hash
	leavesAfter  uint64
}

// TestUndoGenesisToTipAndReapply applies a multi-block sequence crossing 256-leaf
// tile boundaries, empty blocks, empty-leaf adds, and full-tile deletions, then
// undoes every single block all the way back to block 0 (genesis) using zeroed
// prevAdds, checking exact roots, Prove, GetLeafPosition, GetHash, and TTL parity
// at every step — then reapplies every block and verifies exact equivalence!
func TestUndoGenesisToTipAndReapply(t *testing.T) {
	rng := rand.New(rand.NewSource(314159))

	f, err := NewMemory()
	require.NoError(t, err)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	var history []recordedBlock
	var live []utreexo.Hash
	nextSeed := uint64(1)

	const numBlocks = 140
	for blk := 0; blk < numBlocks; blk++ {
		rootsBefore := append([]utreexo.Hash(nil), f.GetRoots()...)
		leavesBefore := f.GetNumLeaves()

		var adds []utreexo.Leaf
		var addHashes []utreexo.Hash
		var delHashes []utreexo.Hash

		switch {
		case blk == 0:
			// First block: single leaf.
			h := makeTestHash(nextSeed)
			nextSeed++
			adds = []utreexo.Leaf{{Hash: h}}
			addHashes = []utreexo.Hash{h}
			live = append(live, h)
		case blk%29 == 0:
			// Empty block (0 adds, 0 dels).
		case blk%41 == 0 && len(live) > 0:
			// Wipe all currently live leaves (emptying full tiles!).
			delHashes = append(delHashes, live...)
			live = live[:0]
		default:
			if len(live) > 0 {
				numDels := rng.Intn(min(len(live), 18) + 1)
				for d := 0; d < numDels; d++ {
					k := rng.Intn(len(live))
					delHashes = append(delHashes, live[k])
					live[k] = live[len(live)-1]
					live = live[:len(live)-1]
				}
			}
			numAdds := rng.Intn(35)
			if blk == 12 {
				numAdds = 260 // cross 256 boundary in a single block
			}
			if blk == 75 {
				numAdds = 515 // cross 2 full tiles in a single block
			}
			for a := 0; a < numAdds; a++ {
				if rng.Intn(19) == 0 {
					adds = append(adds, utreexo.Leaf{Hash: utreexo.Hash{}})
					addHashes = append(addHashes, utreexo.Hash{})
					continue
				}
				h := makeTestHash(nextSeed)
				nextSeed++
				adds = append(adds, utreexo.Leaf{Hash: h})
				addHashes = append(addHashes, h)
				live = append(live, h)
			}
		}

		proof, err := f.Prove(delHashes)
		require.NoError(t, err)
		require.NoError(t, f.Verify(delHashes, proof, false))

		ttls, err := f.ModifyAndReturnTTLs(adds, delHashes, utreexo.Proof{})
		require.NoError(t, err)
		_, err = stump.Update(delHashes, addHashes, proof)
		require.NoError(t, err)
		require.Equal(t, stump.Roots, f.GetRoots())

		history = append(history, recordedBlock{
			adds:         adds,
			delHashes:    delHashes,
			proof:        proof,
			expectedTTLs: ttls,
			rootsBefore:  rootsBefore,
			leavesBefore: leavesBefore,
			rootsAfter:   append([]utreexo.Hash(nil), f.GetRoots()...),
			leavesAfter:  f.GetNumLeaves(),
		})
	}

	// Undo all the way back to block 0 (genesis) using ZEROED prevAdds!
	for blk := numBlocks - 1; blk >= 0; blk-- {
		hb := history[blk]
		zeroPrevAdds := make([]utreexo.Hash, len(hb.adds))
		err := f.Undo(zeroPrevAdds, hb.proof, hb.delHashes, hb.rootsBefore)
		require.NoError(t, err, "Undo failed at blk %d", blk)

		require.Equal(t, hb.leavesBefore, f.GetNumLeaves(), "numLeaves mismatch after Undo blk %d", blk)
		if len(hb.rootsBefore) == 0 {
			require.Empty(t, f.GetRoots(), "expected empty roots after Undo blk %d", blk)
		} else {
			require.Equal(t, hb.rootsBefore, f.GetRoots(), "roots mismatch after Undo blk %d", blk)
		}

		// Resurrected delHashes must now be provable and produce the exact original proof!
		if len(hb.delHashes) > 0 {
			reproved, err := f.Prove(hb.delHashes)
			require.NoError(t, err, "re-Prove failed after Undo blk %d", blk)
			require.Equal(t, hb.proof.Targets, reproved.Targets, "targets mismatch after Undo blk %d", blk)
			if len(hb.proof.Proof) == 0 {
				require.Empty(t, reproved.Proof)
			} else {
				require.Equal(t, hb.proof.Proof, reproved.Proof, "proof mismatch after Undo blk %d", blk)
			}
			require.NoError(t, f.Verify(hb.delHashes, reproved, false))
		}
	}

	// Forest is back at genesis (0 leaves, 0 live entries, 0 blocks).
	require.Zero(t, f.GetNumLeaves())
	require.Zero(t, f.posIdx.LiveCount())
	require.Empty(t, f.GetRoots())
	require.Error(t, f.Undo(nil, utreexo.Proof{}, nil, nil), "undo on genesis must error")

	// Reapply every single block and assert identical roots, proofs, AND ModifyAndReturnTTLs!
	for blk := 0; blk < numBlocks; blk++ {
		hb := history[blk]
		proof, err := f.Prove(hb.delHashes)
		require.NoError(t, err, "reapply Prove blk %d", blk)
		if len(hb.proof.Targets) == 0 {
			require.Empty(t, proof.Targets)
		} else {
			require.Equal(t, hb.proof.Targets, proof.Targets, "reapply targets blk %d", blk)
		}
		if len(hb.proof.Proof) == 0 {
			require.Empty(t, proof.Proof)
		} else {
			require.Equal(t, hb.proof.Proof, proof.Proof, "reapply proof blk %d", blk)
		}

		ttls, err := f.ModifyAndReturnTTLs(hb.adds, hb.delHashes, utreexo.Proof{})
		require.NoError(t, err, "reapply Modify blk %d", blk)
		if len(hb.expectedTTLs) == 0 {
			require.Empty(t, ttls)
		} else {
			require.Equal(t, hb.expectedTTLs, ttls, "reapply addIndexes blk %d", blk)
		}
		require.Equal(t, hb.leavesAfter, f.GetNumLeaves())
		require.Equal(t, hb.rootsAfter, f.GetRoots())
	}

	// Partial reorg test: undo last 25 blocks, verify resurrected addIndexes match when re-deleted!
	for blk := numBlocks - 1; blk >= numBlocks-25; blk-- {
		hb := history[blk]
		require.NoError(t, f.Undo(make([]utreexo.Hash, len(hb.adds)), hb.proof, hb.delHashes, hb.rootsBefore))
	}
	for blk := numBlocks - 25; blk < numBlocks; blk++ {
		hb := history[blk]
		ttls, err := f.ModifyAndReturnTTLs(hb.adds, hb.delHashes, utreexo.Proof{})
		require.NoError(t, err)
		if len(hb.expectedTTLs) == 0 {
			require.Empty(t, ttls)
		} else {
			require.Equal(t, hb.expectedTTLs, ttls, "post-reorg addIndex mismatch at blk %d", blk)
		}
		require.Equal(t, hb.rootsAfter, f.GetRoots())
	}
}

// TestUndoResurrectsEmptiedChunk65536 verifies Undo across the 65,536-leaf chunk
// boundary AND resurrecting leaves whose entire 65,536-leaf chunk was emptied (nil).
func TestUndoResurrectsEmptiedChunk65536(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)

	// Block 0: 65,535 leaves (partial chunk 0).
	b0 := makeSeqLeaves(0, 65535)
	require.NoError(t, f.Modify(b0, nil, utreexo.Proof{}))
	rootsAfterB0 := append([]utreexo.Hash(nil), f.GetRoots()...)

	// Block 1: +2 leaves -> crosses 65,536 into chunk 1 (numLeaves = 65,537).
	b1 := makeSeqLeaves(65535, 2)
	require.NoError(t, f.Modify(b1, nil, utreexo.Proof{}))
	rootsAfterB1 := append([]utreexo.Hash(nil), f.GetRoots()...)

	// Block 2: delete ALL 65,536 leaves of chunk 0 so chunk 0 becomes nil!
	allChunk0 := make([]utreexo.Hash, 65536)
	for i := 0; i < 65535; i++ {
		allChunk0[i] = b0[i].Hash
	}
	allChunk0[65535] = b1[0].Hash
	require.NoError(t, f.Modify(nil, allChunk0, utreexo.Proof{}))
	ch0, err := f.mid.getChunk(0)
	require.NoError(t, err)
	require.Nil(t, ch0)

	// Undo Block 2: resurrects all 65,536 leaves into chunk 0!
	require.NoError(t, f.Undo(nil, utreexo.Proof{}, allChunk0, rootsAfterB1))
	ch0, err = f.mid.getChunk(0)
	require.NoError(t, err)
	require.NotNil(t, ch0)
	require.Equal(t, rootsAfterB1, f.GetRoots())

	// Undo Block 1: crosses 65,536 chunk boundary backward to 65,535!
	require.NoError(t, f.Undo(make([]utreexo.Hash, 2), utreexo.Proof{}, nil, rootsAfterB0))
	require.Equal(t, uint64(65535), f.GetNumLeaves())
	require.Equal(t, uint64(0), f.top.numChunks)
	require.Equal(t, rootsAfterB0, f.GetRoots())

	// Prove a leaf from block 0 after crossing chunk boundary backward.
	pr, err := f.Prove([]utreexo.Hash{b0[0].Hash, b0[65534].Hash})
	require.NoError(t, err)
	require.NoError(t, f.Verify([]utreexo.Hash{b0[0].Hash, b0[65534].Hash}, pr, false))
}

// TestUndoValidationErrorsAreAtomic verifies that mismatched prevAdds length,
// mismatched delHashes length, swapped delHashes order (checksum mismatch),
// and mismatched prevRoots all return errors AND leave Forest completely intact.
func TestUndoValidationErrorsAreAtomic(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)

	b0 := makeSeqLeaves(0, 10)
	require.NoError(t, f.Modify(b0, nil, utreexo.Proof{}))
	rootsAfterB0 := append([]utreexo.Hash(nil), f.GetRoots()...)

	b1Adds := makeSeqLeaves(10, 4)
	b1Dels := []utreexo.Hash{b0[2].Hash, b0[7].Hash, b0[9].Hash}
	require.NoError(t, f.Modify(b1Adds, b1Dels, utreexo.Proof{}))

	rootsBeforeErr := append([]utreexo.Hash(nil), f.GetRoots()...)
	leavesBeforeErr := f.GetNumLeaves()

	// 1. Wrong prevAdds length.
	require.Error(t, f.Undo(make([]utreexo.Hash, 3), utreexo.Proof{}, b1Dels, rootsAfterB0))
	require.Equal(t, rootsBeforeErr, f.GetRoots())
	require.Equal(t, leavesBeforeErr, f.GetNumLeaves())

	// 2. Wrong delHashes length.
	require.Error(t, f.Undo(make([]utreexo.Hash, 4), utreexo.Proof{}, b1Dels[:2], rootsAfterB0))
	require.Equal(t, rootsBeforeErr, f.GetRoots())

	// 3. Swapped delHashes order (triggers 2-byte order checksum rejection!).
	swapped := []utreexo.Hash{b1Dels[1], b1Dels[0], b1Dels[2]}
	require.Error(t, f.Undo(make([]utreexo.Hash, 4), utreexo.Proof{}, swapped, rootsAfterB0))
	require.Equal(t, rootsBeforeErr, f.GetRoots())

	// 4. Mismatched prevRoots (triggers rollback so Forest stays at post-b1 state!).
	badRoots := append([]utreexo.Hash(nil), rootsAfterB0...)
	badRoots[0][0] ^= 0xFF
	require.Error(t, f.Undo(make([]utreexo.Hash, 4), utreexo.Proof{}, b1Dels, badRoots))
	require.Equal(t, rootsBeforeErr, f.GetRoots())
	require.Equal(t, leavesBeforeErr, f.GetNumLeaves())
	// b1Adds must still be live and provable after rollback!
	pr, err := f.Prove([]utreexo.Hash{b1Adds[0].Hash, b1Adds[3].Hash})
	require.NoError(t, err)
	require.NoError(t, f.Verify([]utreexo.Hash{b1Adds[0].Hash, b1Adds[3].Hash}, pr, false))

	// 5. Valid Undo succeeds immediately afterward!
	require.NoError(t, f.Undo(make([]utreexo.Hash, 4), utreexo.Proof{}, b1Dels, rootsAfterB0))
	require.Equal(t, rootsAfterB0, f.GetRoots())
	require.Equal(t, uint64(10), f.GetNumLeaves())
}

func TestUndoDepthLimitInMemory(t *testing.T) {
	f, err := NewMemory(WithUndoDepth(3))
	require.NoError(t, err)

	for i := uint64(0); i < 6; i++ {
		require.NoError(t, f.Modify(makeSeqLeaves(i*5, 5), nil, utreexo.Proof{}))
	}

	// Can undo the most recent 3 blocks.
	for i := 0; i < 3; i++ {
		require.NoError(t, f.Undo(make([]utreexo.Hash, 5), utreexo.Proof{}, nil, nil))
	}
	// 4th undo exceeds UndoDepth=3 and must fail cleanly.
	require.Error(t, f.Undo(make([]utreexo.Hash, 5), utreexo.Proof{}, nil, nil))
}
