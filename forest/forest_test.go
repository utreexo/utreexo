package forest

import (
	"crypto/sha256"
	"encoding/binary"
	"math"
	"math/rand"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

func makeTestHash(seed uint64) utreexo.Hash {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], seed)
	return utreexo.Hash(sha256.Sum256(buf[:]))
}

func makeSeqLeaves(start, count uint64) []utreexo.Leaf {
	leaves := make([]utreexo.Leaf, count)
	for i := uint64(0); i < count; i++ {
		leaves[i] = utreexo.Leaf{
			Hash:     makeTestHash(start + i + 1),
			Remember: true,
		}
	}
	return leaves
}

// assertForestMatchesPollard verifies bit-for-bit parity of Roots, NumLeaves,
// TreeRows, GetLeafPosition, GetHash (all valid positions for small trees),
// and Prove/Verify against Pollard, MapPollard, and Stump.
func assertForestMatchesReferences(
	t *testing.T,
	f *Forest,
	p *utreexo.Pollard,
	mp *utreexo.MapPollard,
	stump *utreexo.Stump,
	liveHashes []utreexo.Hash,
	rng *rand.Rand,
	checkAllGetHash bool,
) {
	t.Helper()

	require.Equal(t, p.GetNumLeaves(), f.GetNumLeaves(), "NumLeaves mismatch vs Pollard")
	require.Equal(t, mp.GetNumLeaves(), f.GetNumLeaves(), "NumLeaves mismatch vs MapPollard")
	require.Equal(t, stump.NumLeaves, f.GetNumLeaves(), "NumLeaves mismatch vs Stump")

	require.Equal(t, p.GetTreeRows(), f.GetTreeRows(), "TreeRows mismatch")

	fRoots := f.GetRoots()
	require.Equal(t, p.GetRoots(), fRoots, "Roots mismatch vs Pollard (numLeaves=%d)", f.GetNumLeaves())
	require.Equal(t, mp.GetRoots(), fRoots, "Roots mismatch vs MapPollard (numLeaves=%d)", f.GetNumLeaves())
	require.Equal(t, stump.Roots, fRoots, "Roots mismatch vs Stump (numLeaves=%d)", f.GetNumLeaves())

	treeRows := f.GetTreeRows()

	// Check GetLeafPosition and GetHash on sampled (or all) live leaves.
	checkCount := len(liveHashes)
	if !checkAllGetHash && checkCount > 64 {
		checkCount = 64
	}
	for i := 0; i < checkCount; i++ {
		idx := i
		if !checkAllGetHash && len(liveHashes) > 64 {
			idx = rng.Intn(len(liveHashes))
		}
		h := liveHashes[idx]
		fPos, fOk := f.GetLeafPosition(h)
		pPos, pOk := p.GetLeafPosition(h)
		mpPos, mpOk := mp.GetLeafPosition(h)
		require.True(t, fOk, "Forest missing live hash")
		require.True(t, pOk, "Pollard missing live hash")
		require.True(t, mpOk, "MapPollard missing live hash")

		wantPos63 := utreexo.TranslatePos(pPos, treeRows, DefaultForestRows)
		mpPos63 := utreexo.TranslatePos(mpPos, treeRows, DefaultForestRows)
		require.Equal(t, wantPos63, fPos, "GetLeafPosition mismatch vs Pollard (numLeaves=%d)", f.GetNumLeaves())
		require.Equal(t, mpPos63, fPos, "GetLeafPosition mismatch vs MapPollard (numLeaves=%d)", f.GetNumLeaves())
		require.Equal(t, h, f.GetHash(fPos), "GetHash(GetLeafPosition(h)) != h")
	}

	// For smaller trees, exhaustively check GetHash over every position in TreeRows space.
	if checkAllGetHash && f.GetNumLeaves() > 0 && treeRows <= 10 {
		numLeaves := f.GetNumLeaves()
		maxPos := uint64(2<<treeRows) - 1
		for pos := uint64(0); pos < maxPos; pos++ {
			pos63 := utreexo.TranslatePos(pos, treeRows, DefaultForestRows)
			row := utreexo.DetectRow(pos63, DefaultForestRows)
			offset := pos63 - startPositionAtRow63(row)
			fHash := f.GetHash(pos63)
			if offset >= (numLeaves >> row) {
				require.Equal(t, utreexo.Hash{}, fHash,
					"out-of-forest pos should read empty: treePos=%d pos63=%d numLeaves=%d", pos, pos63, numLeaves)
				continue
			}
			pHash := p.GetHash(pos63)
			mpHash := mp.GetHash(pos63)
			require.Equal(t, pHash, fHash, "GetHash mismatch vs Pollard at treePos=%d pos63=%d (numLeaves=%d, rows=%d)",
				pos, pos63, numLeaves, treeRows)
			require.Equal(t, mpHash, fHash, "GetHash mismatch vs MapPollard at treePos=%d pos63=%d (numLeaves=%d, rows=%d)",
				pos, pos63, numLeaves, treeRows)
		}
	}

	// Prove a random subset (unsorted caller order) and verify bit-for-bit equality vs Pollard & MapPollard.
	if len(liveHashes) > 0 {
		k := 1 + rng.Intn(min(len(liveHashes), 32))
		perm := rng.Perm(len(liveHashes))[:k]
		subset := make([]utreexo.Hash, k)
		for i, pi := range perm {
			subset[i] = liveHashes[pi]
		}

		fProof, err := f.Prove(subset)
		require.NoError(t, err)
		pProof, err := p.Prove(subset)
		require.NoError(t, err)
		mpProof, err := mp.Prove(subset)
		require.NoError(t, err)

		require.Equal(t, pProof.Targets, fProof.Targets, "Proof.Targets mismatch vs Pollard")
		require.Equal(t, mpProof.Targets, fProof.Targets, "Proof.Targets mismatch vs MapPollard")
		if len(pProof.Proof) == 0 {
			require.Empty(t, fProof.Proof, "expected empty Proof.Proof")
		} else {
			require.Equal(t, pProof.Proof, fProof.Proof, "Proof.Proof mismatch vs Pollard")
			require.Equal(t, mpProof.Proof, fProof.Proof, "Proof.Proof mismatch vs MapPollard")
		}

		// Cryptographic verification through both Forest.Verify and utreexo.Verify.
		require.NoError(t, f.Verify(subset, fProof, false))
		_, err = utreexo.Verify(*stump, subset, fProof)
		require.NoError(t, err)
	}
}

// TestDifferentialRandomBlocks exercises random add/delete sequences including
// empty blocks, 1-leaf trees, empty-leaf adds, full-subtree deletions, and
// partial tail tiles against Pollard, MapPollard, and Stump.
func TestDifferentialRandomBlocks(t *testing.T) {
	rng := rand.New(rand.NewSource(42))

	f, err := NewMemory()
	require.NoError(t, err)
	p := utreexo.NewAccumulator()
	mp := utreexo.NewMapPollard(true)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	var live []utreexo.Hash
	nextSeed := uint64(1)

	// Start with empty state check.
	assertForestMatchesReferences(t, f, &p, &mp, &stump, live, rng, true)

	// Edge case: 1 leaf add, prove, delete, then add again.
	{
		h1 := makeTestHash(nextSeed)
		nextSeed++
		adds := []utreexo.Leaf{{Hash: h1, Remember: true}}
		require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
		require.NoError(t, p.Modify(adds, nil, utreexo.Proof{}))
		require.NoError(t, mp.Modify(adds, nil, utreexo.Proof{}))
		_, err := stump.Update(nil, []utreexo.Hash{h1}, utreexo.Proof{})
		require.NoError(t, err)
		live = append(live, h1)
		assertForestMatchesReferences(t, f, &p, &mp, &stump, live, rng, true)

		// Delete the sole leaf.
		proof, err := f.Prove([]utreexo.Hash{h1})
		require.NoError(t, err)
		require.NoError(t, f.Modify(nil, []utreexo.Hash{h1}, utreexo.Proof{}))
		require.NoError(t, p.Modify(nil, []utreexo.Hash{h1}, proof))
		require.NoError(t, mp.Modify(nil, []utreexo.Hash{h1}, proof))
		_, err = stump.Update([]utreexo.Hash{h1}, nil, proof)
		require.NoError(t, err)
		live = live[:0]
		assertForestMatchesReferences(t, f, &p, &mp, &stump, live, rng, true)
		_, ok := f.GetLeafPosition(h1)
		require.False(t, ok)
		require.Equal(t, utreexo.Hash{}, f.GetHash(0))
	}

	// Run 250 randomized blocks crossing 255/256/257/512/1024 boundaries,
	// including empty blocks, empty-leaf adds, and full-forest wipes.
	for blk := 0; blk < 250; blk++ {
		var adds []utreexo.Leaf
		var addHashes []utreexo.Hash
		var delHashes []utreexo.Hash

		switch {
		case blk%37 == 0:
			// Empty block (0 adds, 0 dels).
		case blk%53 == 0 && len(live) > 0:
			// Full wipe of all remaining live leaves!
			delHashes = append(delHashes, live...)
			live = live[:0]
		default:
			// Random deletes.
			if len(live) > 0 {
				numDels := rng.Intn(min(len(live), 20) + 1)
				for d := 0; d < numDels; d++ {
					idx := rng.Intn(len(live))
					delHashes = append(delHashes, live[idx])
					live[idx] = live[len(live)-1]
					live = live[:len(live)-1]
				}
			}
			// Random adds.
			numAdds := rng.Intn(30)
			if blk == 10 {
				numAdds = 260 // jump directly across 256 boundary
			}
			for a := 0; a < numAdds; a++ {
				h := makeTestHash(nextSeed)
				nextSeed++
				adds = append(adds, utreexo.Leaf{Hash: h, Remember: true})
				addHashes = append(addHashes, h)
				live = append(live, h)
			}
		}

		// Prove deletions before modifying.
		fProof, err := f.Prove(delHashes)
		require.NoError(t, err, "blk %d Forest.Prove", blk)
		pProof, err := p.Prove(delHashes)
		require.NoError(t, err, "blk %d Pollard.Prove", blk)
		mpProof, err := mp.Prove(delHashes)
		require.NoError(t, err, "blk %d MapPollard.Prove", blk)

		if len(pProof.Targets) == 0 {
			require.Empty(t, fProof.Targets, "blk %d expected empty targets", blk)
			require.Empty(t, mpProof.Targets, "blk %d expected empty mp targets", blk)
		} else {
			require.Equal(t, pProof.Targets, fProof.Targets, "blk %d targets vs Pollard", blk)
			require.Equal(t, mpProof.Targets, fProof.Targets, "blk %d targets vs MapPollard", blk)
		}
		if len(pProof.Proof) == 0 {
			require.Empty(t, fProof.Proof, "blk %d expected empty proof", blk)
		} else {
			require.Equal(t, pProof.Proof, fProof.Proof, "blk %d proof vs Pollard", blk)
			require.Equal(t, mpProof.Proof, fProof.Proof, "blk %d proof vs MapPollard", blk)
		}

		require.NoError(t, f.Verify(delHashes, fProof, false), "blk %d Forest.Verify", blk)

		// Apply to all four accumulators.
		require.NoError(t, f.Modify(adds, delHashes, utreexo.Proof{}), "blk %d Forest.Modify", blk)
		require.NoError(t, p.Modify(adds, delHashes, pProof), "blk %d Pollard.Modify", blk)
		require.NoError(t, mp.Modify(adds, delHashes, mpProof), "blk %d MapPollard.Modify", blk)
		_, err = stump.Update(delHashes, addHashes, fProof)
		require.NoError(t, err, "blk %d Stump.Update", blk)

		checkAll := f.GetNumLeaves() <= 512 && blk%5 == 0
		assertForestMatchesReferences(t, f, &p, &mp, &stump, live, rng, checkAll)
	}
}

// TestDifferentialEmptyLeaves exercises empty-leaf additions (Hash{}) mixed with
// real leaves and deletions across tile boundaries, verifying bit-for-bit parity
// against legacy utreexo.Forest and utreexo.Stump.
func TestDifferentialEmptyLeaves(t *testing.T) {
	rng := rand.New(rand.NewSource(1234))

	f, err := NewMemory()
	require.NoError(t, err)
	legacy, err := utreexo.OpenForest(t.TempDir())
	require.NoError(t, err)
	defer func() { _ = legacy.Close([32]byte{}) }()
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	var live []utreexo.Hash
	nextSeed := uint64(50000)

	for blk := 0; blk < 120; blk++ {
		var adds []utreexo.Leaf
		var addHashes []utreexo.Hash
		var delHashes []utreexo.Hash

		if len(live) > 0 && rng.Intn(2) == 0 {
			numDels := rng.Intn(min(len(live), 12) + 1)
			for d := 0; d < numDels; d++ {
				idx := rng.Intn(len(live))
				delHashes = append(delHashes, live[idx])
				live[idx] = live[len(live)-1]
				live = live[:len(live)-1]
			}
		}

		numAdds := rng.Intn(25)
		if blk == 15 {
			numAdds = 260 // cross tile boundary with mixed empty leaves
		}
		for a := 0; a < numAdds; a++ {
			if rng.Intn(4) == 0 {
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

		fProof, err := f.Prove(delHashes)
		require.NoError(t, err, "blk %d Forest.Prove", blk)
		lProof, err := legacy.Prove(delHashes)
		require.NoError(t, err, "blk %d legacy.Prove", blk)

		if len(lProof.Targets) == 0 {
			require.Empty(t, fProof.Targets)
		} else {
			require.Equal(t, lProof.Targets, fProof.Targets, "blk %d targets", blk)
		}
		if len(lProof.Proof) == 0 {
			require.Empty(t, fProof.Proof)
		} else {
			require.Equal(t, lProof.Proof, fProof.Proof, "blk %d proof", blk)
		}
		require.NoError(t, f.Verify(delHashes, fProof, false))

		fTTLs, err := f.ModifyAndReturnTTLs(adds, delHashes, utreexo.Proof{})
		require.NoError(t, err, "blk %d Forest.ModifyAndReturnTTLs", blk)
		lTTLs, err := legacy.ModifyAndReturnTTLs(adds, delHashes, utreexo.Proof{})
		require.NoError(t, err, "blk %d legacy.ModifyAndReturnTTLs", blk)
		if len(lTTLs) == 0 {
			require.Empty(t, fTTLs)
		} else {
			require.Equal(t, lTTLs, fTTLs, "blk %d addIndexes", blk)
		}
		_, err = stump.Update(delHashes, addHashes, fProof)
		require.NoError(t, err, "blk %d Stump.Update", blk)

		require.Equal(t, legacy.GetNumLeaves(), f.GetNumLeaves(), "blk %d numLeaves", blk)
		require.Equal(t, legacy.GetRoots(), f.GetRoots(), "blk %d roots vs legacy", blk)
		require.Equal(t, stump.Roots, f.GetRoots(), "blk %d roots vs stump", blk)

		// Verify GetLeafPosition and GetHash on sampled live leaves.
		for i := 0; i < min(len(live), 10); i++ {
			h := live[rng.Intn(len(live))]
			fp, fok := f.GetLeafPosition(h)
			lp, lok := legacy.GetLeafPosition(h)
			require.True(t, fok && lok)
			require.Equal(t, lp, fp, "blk %d GetLeafPosition", blk)
			require.Equal(t, h, f.GetHash(fp))
			require.Equal(t, legacy.GetHash(fp), f.GetHash(fp))
		}
	}
}

// TestTierBoundaries65536 explicitly exercises power-of-2 boundaries across
// Tier 0 (255, 256, 257), Tier 1 (65535, 65536, 65537), and Tier 2 (131072+ leaves),
// including emptying whole tiles and whole 65,536-leaf chunks, verifying against
// MapPollard and Stump.
func TestTierBoundaries65536(t *testing.T) {
	rng := rand.New(rand.NewSource(99))

	f, err := NewMemory()
	require.NoError(t, err)
	mp := utreexo.NewMapPollard(true)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	var live []utreexo.Hash
	nextSeed := uint64(100000)

	applyStep := func(numAdds int, delIdxs []int) {
		t.Helper()
		delHashes := make([]utreexo.Hash, len(delIdxs))
		// Mark and remove from live cleanly.
		delSet := make(map[int]struct{}, len(delIdxs))
		for i, idx := range delIdxs {
			delHashes[i] = live[idx]
			delSet[idx] = struct{}{}
		}
		if len(delIdxs) > 0 {
			kept := live[:0]
			for i, h := range live {
				if _, ok := delSet[i]; !ok {
					kept = append(kept, h)
				}
			}
			live = kept
		}

		adds := make([]utreexo.Leaf, numAdds)
		addHashes := make([]utreexo.Hash, numAdds)
		for i := 0; i < numAdds; i++ {
			h := makeTestHash(nextSeed)
			nextSeed++
			adds[i] = utreexo.Leaf{Hash: h, Remember: true}
			addHashes[i] = h
			live = append(live, h)
		}

		fProof, err := f.Prove(delHashes)
		require.NoError(t, err)
		mpProof, err := mp.Prove(delHashes)
		require.NoError(t, err)
		if len(mpProof.Targets) == 0 {
			require.Empty(t, fProof.Targets)
		} else {
			require.Equal(t, mpProof.Targets, fProof.Targets)
		}
		if len(mpProof.Proof) == 0 {
			require.Empty(t, fProof.Proof)
		} else {
			require.Equal(t, mpProof.Proof, fProof.Proof)
		}
		require.NoError(t, f.Verify(delHashes, fProof, false))

		require.NoError(t, f.Modify(adds, delHashes, utreexo.Proof{}))
		require.NoError(t, mp.Modify(adds, delHashes, mpProof))
		_, err = stump.Update(delHashes, addHashes, fProof)
		require.NoError(t, err)

		require.Equal(t, mp.GetNumLeaves(), f.GetNumLeaves())
		require.Equal(t, mp.GetRoots(), f.GetRoots())
		require.Equal(t, stump.Roots, f.GetRoots())

		// Sample GetLeafPosition + GetHash + Prove across all tiers.
		if len(live) > 0 {
			treeRows := f.GetTreeRows()
			probeCount := min(len(live), 16)
			probeHashes := make([]utreexo.Hash, probeCount)
			for i := 0; i < probeCount; i++ {
				h := live[rng.Intn(len(live))]
				probeHashes[i] = h
				fPos, fOk := f.GetLeafPosition(h)
				mpPos, mpOk := mp.GetLeafPosition(h)
				require.True(t, fOk && mpOk)
				require.Equal(t, utreexo.TranslatePos(mpPos, treeRows, DefaultForestRows), fPos)
				require.Equal(t, h, f.GetHash(fPos))
			}

			// Deduplicate probeHashes for Prove comparison.
			seen := make(map[utreexo.Hash]struct{}, len(probeHashes))
			uniq := probeHashes[:0]
			for _, h := range probeHashes {
				if _, ok := seen[h]; !ok {
					seen[h] = struct{}{}
					uniq = append(uniq, h)
				}
			}
			fp, err := f.Prove(uniq)
			require.NoError(t, err)
			mpp, err := mp.Prove(uniq)
			require.NoError(t, err)
			require.Equal(t, mpp.Targets, fp.Targets)
			require.Equal(t, mpp.Proof, fp.Proof)
			require.NoError(t, f.Verify(uniq, fp, false))

			// Also verify root hashes read via GetHash at every root position!
			rootPositions := utreexo.RootPositions(f.GetNumLeaves(), DefaultForestRows)
			roots := f.GetRoots()
			for i, rPos := range rootPositions {
				require.Equal(t, roots[i], f.GetHash(rPos), "GetHash(rootPos[%d]) mismatch", i)
			}
		}
	}

	// Walk directly across 255 -> 256 -> 257 -> 65535 -> 65536 -> 65537 -> 131073 -> 131330.
	applyStep(255, nil)
	applyStep(1, []int{0, 127, 254})                       // hits 256 leaves, deletes in tile 0
	applyStep(1, nil)                                      // 257 leaves (tile 0 full + 1 in partial tail tile)
	applyStep(65278, nil)                                  // 65535 leaves (partial tail chunk + partial tail tile)
	applyStep(1, []int{0, 100, len(live) - 1})             // 65536 leaves (completes chunk 0 -> enters Tier 2!)
	applyStep(1, nil)                                      // 65537 leaves (chunk 0 in Tier 2 + 1 leaf in chunk 1!)
	applyStep(65535, []int{0, 1, 2, len(live) - 1})        // 131072 leaves (2 full chunks in Tier 2!)
	applyStep(258, []int{0, len(live) / 2, len(live) - 1}) // 131330 leaves (2 full chunks + 1 full tile + 2 tail leaves)

	// Delete a contiguous span covering an entire tile AND verify chunk emptying works cleanly.
	var delBatch []int
	for i := 0; i < 1000 && i < len(live); i++ {
		delBatch = append(delBatch, i)
	}
	applyStep(10, delBatch)
}

// TestEmptyWholeChunkDeletion verifies deleting all 65,536 leaves of chunk 0
// leaves chunk 0 nil in midTree while Tier 2 and chunk 1 remain completely consistent.
func TestEmptyWholeChunkDeletion(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)
	stump := utreexo.Stump{Roots: []utreexo.Hash{}}

	// Add chunk 0 (65,536 leaves) + 3 leaves in chunk 1.
	chunk0 := makeSeqLeaves(0, 65536)
	chunk0Hashes := make([]utreexo.Hash, 65536)
	for i, l := range chunk0 {
		chunk0Hashes[i] = l.Hash
	}
	require.NoError(t, f.Modify(chunk0, nil, utreexo.Proof{}))
	_, err = stump.Update(nil, chunk0Hashes, utreexo.Proof{})
	require.NoError(t, err)

	chunk1 := makeSeqLeaves(65536, 3)
	chunk1Hashes := []utreexo.Hash{chunk1[0].Hash, chunk1[1].Hash, chunk1[2].Hash}
	require.NoError(t, f.Modify(chunk1, nil, utreexo.Proof{}))
	_, err = stump.Update(nil, chunk1Hashes, utreexo.Proof{})
	require.NoError(t, err)
	require.Equal(t, stump.Roots, f.GetRoots())

	// Delete all 65,536 leaves of chunk 0 in batches of 4,096.
	for off := 0; off < 65536; off += 4096 {
		dels := chunk0Hashes[off : off+4096]
		proof, err := f.Prove(dels)
		require.NoError(t, err)
		require.NoError(t, f.Verify(dels, proof, false))
		require.NoError(t, f.Modify(nil, dels, utreexo.Proof{}))
		_, err = stump.Update(dels, nil, proof)
		require.NoError(t, err)
		require.Equal(t, stump.Roots, f.GetRoots())
	}

	// Chunk 0 must now be nil (freed) and its root must be empty!
	ch0, err := f.mid.getChunk(0)
	require.NoError(t, err)
	require.Nil(t, ch0)
	require.Equal(t, utreexo.Hash{}, f.GetRoots()[0])

	// Remaining leaves in chunk 1 still prove & verify cleanly.
	p1, err := f.Prove(chunk1Hashes)
	require.NoError(t, err)
	require.NoError(t, f.Verify(chunk1Hashes, p1, false))
}

// TestModifyAtomicityOnError verifies that an invalid delHash, empty delHash,
// or duplicate delHash leaves the Forest completely unchanged.
func TestModifyAtomicityOnError(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)

	adds := makeSeqLeaves(0, 10)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
	rootsBefore := f.GetRoots()
	numBefore := f.GetNumLeaves()

	unknown := makeTestHash(999999)
	newAdds := makeSeqLeaves(100, 5)

	// Unknown hash in delHashes.
	require.Error(t, f.Modify(newAdds, []utreexo.Hash{adds[0].Hash, unknown}, utreexo.Proof{}))
	require.Equal(t, numBefore, f.GetNumLeaves())
	require.Equal(t, rootsBefore, f.GetRoots())

	// Duplicate hash in delHashes.
	require.Error(t, f.Modify(newAdds, []utreexo.Hash{adds[1].Hash, adds[1].Hash}, utreexo.Proof{}))
	require.Equal(t, numBefore, f.GetNumLeaves())
	require.Equal(t, rootsBefore, f.GetRoots())

	// Empty hash in delHashes.
	require.Error(t, f.Modify(newAdds, []utreexo.Hash{{}}, utreexo.Proof{}))
	require.Equal(t, numBefore, f.GetNumLeaves())
	require.Equal(t, rootsBefore, f.GetRoots())

	// Original leaves must still be live and provable.
	_, err = f.Prove([]utreexo.Hash{adds[0].Hash, adds[1].Hash})
	require.NoError(t, err)
}

// TestVerifyRejectsTamperedProof ensures Forest.Verify performs full cryptographic
// verification and rejects wrong hashes, wrong targets, and corrupted proof hashes.
func TestVerifyRejectsTamperedProof(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)

	adds := makeSeqLeaves(0, 20)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))

	dels := []utreexo.Hash{adds[3].Hash, adds[11].Hash}
	proof, err := f.Prove(dels)
	require.NoError(t, err)
	require.NoError(t, f.Verify(dels, proof, false))

	// Wrong leaf hash.
	badDels := []utreexo.Hash{makeTestHash(77777), adds[11].Hash}
	require.Error(t, f.Verify(badDels, proof, false))

	// Mismatched target length.
	require.Error(t, f.Verify(dels[:1], proof, false))

	// Corrupted proof sibling hash.
	badProof := utreexo.Proof{
		Targets: append([]uint64(nil), proof.Targets...),
		Proof:   append([]utreexo.Hash(nil), proof.Proof...),
	}
	badProof.Proof[0][0] ^= 0xFF
	require.Error(t, f.Verify(dels, badProof, false))

	// Truncated proof.
	truncProof := utreexo.Proof{
		Targets: proof.Targets,
		Proof:   proof.Proof[:len(proof.Proof)-1],
	}
	require.Error(t, f.Verify(dels, truncProof, false))
}

// --- Ported adversarial & serving correctness tests ---

func adversarialPositions() []uint64 {
	positions := []uint64{
		0, 1, 2, 3,
		math.MaxUint64,
		math.MaxUint64 - 1,
		math.MaxUint64 >> 1,
	}
	for r := uint8(0); r < 64; r++ {
		positions = append(positions, uint64(1)<<r, (uint64(1)<<r)-1)
	}
	return positions
}

func TestForestGetHashAdversarialPositions(t *testing.T) {
	probes := adversarialPositions()

	for _, numLeaves := range []int{0, 1, 2, 3, 7, 8, 9, 100, 255, 256, 257, 1000, 65536, 65537} {
		f, err := NewMemory()
		require.NoError(t, err)

		adds := make([]utreexo.Leaf, numLeaves)
		for i := range adds {
			var h utreexo.Hash
			binary.LittleEndian.PutUint64(h[:], uint64(i)+1)
			adds[i] = utreexo.Leaf{Hash: h}
		}
		if len(adds) > 0 {
			require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
		}

		// Spot-check recorded leaves read back at their positions.
		step := 1
		if numLeaves > 1024 {
			step = 251
		}
		for i := 0; i < numLeaves; i += step {
			require.Equal(t, adds[i].Hash, f.GetHash(uint64(i)),
				"leaf %d of %d should read back", i, numLeaves)
		}

		// No adversarial position may panic.
		for _, pos := range probes {
			require.NotPanics(t, func() { f.GetHash(pos) },
				"GetHash panicked at pos=%d with %d leaves", pos, numLeaves)
		}
	}
}

func TestForestGetHashReadsCorrectly(t *testing.T) {
	const numLeaves = 16
	adds := makeSeqLeaves(0, numLeaves)

	f, err := NewMemory()
	require.NoError(t, err)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))

	for i, l := range adds {
		pos, found := f.GetLeafPosition(l.Hash)
		require.True(t, found, "leaf %d present", i)
		require.Equal(t, l.Hash, f.GetHash(pos), "leaf %d reads back", i)
	}

	unknown := makeTestHash(numLeaves + 1000)
	_, found := f.GetLeafPosition(unknown)
	require.False(t, found, "unknown hash must not resolve")

	const deleted = 5
	delPos, found := f.GetLeafPosition(adds[deleted].Hash)
	require.True(t, found)
	require.NoError(t, f.Modify(nil, []utreexo.Hash{adds[deleted].Hash}, utreexo.Proof{}))

	// Spent leaf is evicted from live position index AND reads empty at old pos.
	_, found = f.GetLeafPosition(adds[deleted].Hash)
	require.False(t, found, "spent leaf must not resolve in live position index")
	require.Equal(t, utreexo.Hash{}, f.GetHash(delPos), "spent leaf must read empty through GetHash")

	for i, l := range adds {
		if i == deleted {
			continue
		}
		pos, ok := f.GetLeafPosition(l.Hash)
		require.True(t, ok, "surviving leaf %d present", i)
		require.Equal(t, l.Hash, f.GetHash(pos), "surviving leaf %d reads back", i)
	}
}

func TestForestString(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)
	adds := makeSeqLeaves(0, 4)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))
	s := f.String()
	require.NotEmpty(t, s)
}

func FuzzGetHashAdversarial(f *testing.F) {
	f.Add(uint64(0), uint8(0))
	f.Add(uint64(math.MaxUint64), uint8(1))
	f.Add(uint64(math.MaxUint64-1), uint8(8))
	f.Add(uint64(1)<<63, uint8(7))
	f.Add(uint64(255), uint8(255))

	// Prebuild a few representative forests so fuzzing is blazing fast.
	forests := make([]*Forest, 5)
	sizes := []uint64{0, 1, 7, 256, 300}
	for idx, sz := range sizes {
		fr, err := NewMemory()
		if err != nil {
			f.Fatal(err)
		}
		if sz > 0 {
			if err := fr.Modify(makeSeqLeaves(0, sz), nil, utreexo.Proof{}); err != nil {
				f.Fatal(err)
			}
			// Delete a few leaves to exercise move-up paths.
			if sz >= 7 {
				_ = fr.Modify(nil, []utreexo.Hash{makeTestHash(2), makeTestHash(5)}, utreexo.Proof{})
			}
		}
		forests[idx] = fr
	}

	f.Fuzz(func(t *testing.T, pos uint64, shape uint8) {
		fr := forests[int(shape)%len(forests)]
		_ = fr.GetHash(pos)
	})
}

// TestSubtree256ZeroAllocs verifies hot subtree256 kernel operations allocate 0 bytes.
func TestSubtree256ZeroAllocs(t *testing.T) {
	var s subtree256
	var mask mask256
	live := make([]utreexo.Hash, 0, 16)
	for i := 0; i < 16; i++ {
		idx := uint8(i * 15)
		mask.set(idx)
		live = append(live, makeTestHash(uint64(i+1)))
	}

	var exportBuf [tileLeaves]utreexo.Hash
	var delMask mask256
	delMask.set(0)
	delMask.set(45)
	delMask.set(180)

	targs := make([]localTarget, 0, 16)
	frags := make([]localProofFrag, 0, 32)

	checkZero := func(name string, fn func()) {
		t.Helper()
		allocs := testing.AllocsPerRun(100, fn)
		require.Zero(t, allocs, "%s allocated %v times", name, allocs)
	}

	checkZero("loadCompact+rebuildAll", func() {
		s.loadCompact(mask, live)
	})

	var dirty mask256
	dirty.set(30)
	checkZero("updateDirty", func() {
		s.setLeaf(30, makeTestHash(999))
		s.updateDirty(dirty)
	})

	checkZero("exportCompact", func() {
		_, _ = s.exportCompact(exportBuf[:0])
	})

	checkZero("leafPath", func() {
		_, _, _ = s.leafPath(45, tileRows)
	})

	checkZero("proveSubtree", func() {
		targs = targs[:0]
		frags = frags[:0]
		s.proveSubtree(tileRows, 0, delMask, &targs, &frags)
	})

	checkZero("descendLogical", func() {
		_, _, _, _ = s.descendLogical(tileRows, 0, 3, 0b101)
	})
}
