package pollard

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"math/rand"
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

// simChain mirrors utreexo/pollard_test.go's simChain verbatim so we run the
// exact same deterministic block sequences as the legacy Pollard/MapPollard tests.
type simChain struct {
	ttlSlices    [][]utreexo.Hash
	blockHeight  int32
	leafCounter  uint64
	durationMask uint32
	lookahead    int32
	rnd          *rand.Rand
}

func newSimChainWithSeed(duration uint32, seed int64) *simChain {
	var s simChain
	s.blockHeight = -1
	s.durationMask = duration
	s.ttlSlices = make([][]utreexo.Hash, s.durationMask+1)
	s.rnd = rand.New(rand.NewSource(seed))
	s.lookahead = 7
	return &s
}

func (s *simChain) NextBlock(numAdds uint32) ([]utreexo.Leaf, []int32, []utreexo.Hash) {
	s.blockHeight++

	if s.blockHeight == 0 && numAdds == 0 {
		numAdds = 1
	}
	adds := make([]utreexo.Leaf, numAdds)
	durations := make([]int32, numAdds)

	delHashes := s.ttlSlices[0]
	s.ttlSlices = append(s.ttlSlices[1:], []utreexo.Hash{})

	for j := range adds {
		adds[j].Hash[0] = uint8(s.leafCounter)
		adds[j].Hash[1] = uint8(s.leafCounter >> 8)
		adds[j].Hash[2] = uint8(s.leafCounter >> 16)
		adds[j].Hash[3] = 0xff
		adds[j].Hash[4] = uint8(s.leafCounter >> 24)
		adds[j].Hash[5] = uint8(s.leafCounter >> 32)

		durations[j] = int32(s.rnd.Uint32() & s.durationMask)

		if s.blockHeight == 0 {
			durations[j] = 0
		}
		if durations[j] != 0 && durations[j] < s.lookahead {
			adds[j].Remember = true
		}
		if durations[j] != 0 {
			s.ttlSlices[durations[j]-1] = append(s.ttlSlices[durations[j]-1], adds[j].Hash)
		}
		s.leafCounter++
	}

	return adds, durations, delHashes
}

func getAddsAndDels(rng *rand.Rand, currentLeaves, addCount, delCount uint32) ([]utreexo.Leaf, []utreexo.Hash, []uint64) {
	if addCount == 0 {
		return nil, nil, nil
	}
	leaves := make([]utreexo.Leaf, addCount)
	for i := uint32(0); i < addCount; i++ {
		var bs [32]byte
		binary.LittleEndian.PutUint32(bs[:], i+currentLeaves)
		bs[31] = 0xFF
		leaves[i] = utreexo.Leaf{Hash: bs}
	}

	delHashes := make([]utreexo.Hash, delCount)
	delTargets := make([]uint64, delCount)
	prevIdx := make(map[int]struct{}, delCount)
	for i := range delHashes {
		var idx int
		for {
			if addCount == 1 {
				idx = 0
				prevIdx[idx] = struct{}{}
				break
			}
			idx = rng.Intn(int(addCount))
			if _, found := prevIdx[idx]; !found {
				prevIdx[idx] = struct{}{}
				break
			}
		}
		delHashes[i] = leaves[idx].Hash
		delTargets[i] = uint64(idx)
		leaves[idx].Remember = true
	}
	return leaves, delHashes, delTargets
}

type singleModify struct {
	adds []utreexo.Leaf
	dels []utreexo.Hash
}

func applySingleModify(acc utreexo.Utreexo, adds []utreexo.Leaf, dels []utreexo.Hash) error {
	if acc.GetNumLeaves() == 0 {
		if err := acc.Modify(adds, nil, utreexo.Proof{}); err != nil {
			return err
		}
		pr, err := acc.Prove(dels)
		if err != nil {
			return err
		}
		return acc.Modify(nil, dels, pr)
	}
	pr, err := acc.Prove(dels)
	if err != nil {
		return err
	}
	return acc.Modify(adds, dels, pr)
}

// TestLegacyPollardUndo mirrors TestUndo from utreexo/pollard_test.go (all 12 vectors)
// in both CSN (non-full) and full modes.
func TestLegacyPollardUndo(t *testing.T) {
	t.Parallel()

	tests := []struct {
		startAdds  []utreexo.Hash
		startDels  []utreexo.Hash
		modifyAdds []utreexo.Hash
		modifyDels []utreexo.Hash
	}{
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}},
			nil,
			[]utreexo.Hash{{7}, {8}},
			[]utreexo.Hash{{6}, {4}, {2}, {1}, {3}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}},
			nil,
			nil,
			[]utreexo.Hash{{5}, {6}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}},
			nil,
			nil,
			[]utreexo.Hash{{4}, {5}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}},
			nil,
			[]utreexo.Hash{{9}, {10}},
			nil,
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}},
			nil,
			[]utreexo.Hash{{9}, {10}},
			[]utreexo.Hash{{4}, {5}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}},
			nil,
			[]utreexo.Hash{{9}, {10}},
			[]utreexo.Hash{{2}, {3}, {7}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}},
			nil,
			[]utreexo.Hash{{8}, {9}},
			[]utreexo.Hash{{5}, {6}},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}},
			nil,
			[]utreexo.Hash{{14}, {15}, {16}, {17}},
			nil,
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}},
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}},
			[]utreexo.Hash{{8}},
			nil,
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}},
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {6}, {7}},
			[]utreexo.Hash{{8}},
			nil,
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11}, {12}, {13}, {14}, {15}},
			[]utreexo.Hash{{9}, {10}, {11}, {12}},
			[]utreexo.Hash{{16}},
			[]utreexo.Hash{},
		},
		{
			[]utreexo.Hash{{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11}, {12}, {13}, {14}, {15}, {16}},
			[]utreexo.Hash{{9}, {10}, {11}, {12}, {14}},
			nil,
			[]utreexo.Hash{{15}},
		},
	}

	for _, fullMode := range []bool{false, true} {
		for i, tc := range tests {
			p := New(WithFull(fullMode))
			adds := make([]utreexo.Leaf, len(tc.startAdds))
			for j, h := range tc.startAdds {
				adds[j] = utreexo.Leaf{Hash: h, Remember: true}
			}

			require.NoError(t, p.Modify(adds, nil, utreexo.Proof{}), "case %d full=%v", i, fullMode)
			startProof, err := p.Prove(tc.startDels)
			require.NoError(t, err, "case %d full=%v", i, fullMode)
			require.NoError(t, p.Modify(nil, tc.startDels, startProof), "case %d full=%v", i, fullMode)

			beforeRoots := p.GetRoots()
			modAdds := make([]utreexo.Leaf, len(tc.modifyAdds))
			for j, h := range tc.modifyAdds {
				modAdds[j] = utreexo.Leaf{Hash: h}
			}
			modProof, err := p.Prove(tc.modifyDels)
			require.NoError(t, err, "case %d full=%v", i, fullMode)

			require.NoError(t, p.Modify(modAdds, tc.modifyDels, modProof), "case %d full=%v", i, fullMode)
			require.NoError(t, p.sanityCheck(), "case %d full=%v", i, fullMode)

			require.NoError(t, p.Undo(tc.modifyAdds, modProof, tc.modifyDels, beforeRoots), "case %d full=%v", i, fullMode)
			require.NoError(t, p.sanityCheck(), "case %d full=%v", i, fullMode)
			require.Equal(t, beforeRoots, p.GetRoots(), "case %d full=%v", i, fullMode)
		}
	}
}

// TestLegacyPollardModify mirrors TestModify from utreexo/pollard_test.go.
func TestLegacyPollardModify(t *testing.T) {
	t.Parallel()

	mods := []singleModify{
		{
			adds: []utreexo.Leaf{
				{Hash: utreexo.Hash{1}, Remember: true},
				{Hash: utreexo.Hash{2}, Remember: true},
				{Hash: utreexo.Hash{3}, Remember: true},
				{Hash: utreexo.Hash{4}, Remember: true},
				{Hash: utreexo.Hash{5}, Remember: true},
				{Hash: utreexo.Hash{6}, Remember: true},
				{Hash: utreexo.Hash{7}, Remember: true},
				{Hash: utreexo.Hash{8}, Remember: true},
				{Hash: utreexo.Hash{9}, Remember: true},
				{Hash: utreexo.Hash{10}, Remember: true},
				{Hash: utreexo.Hash{11}, Remember: true},
				{Hash: utreexo.Hash{12}, Remember: true},
				{Hash: utreexo.Hash{13}, Remember: true},
				{Hash: utreexo.Hash{14}, Remember: true},
				{Hash: utreexo.Hash{15}, Remember: true},
				{Hash: utreexo.Hash{16}, Remember: true},
				{Hash: utreexo.Hash{17}, Remember: true},
				{Hash: utreexo.Hash{18}, Remember: true},
				{Hash: utreexo.Hash{19}, Remember: true},
				{Hash: utreexo.Hash{20}, Remember: true},
				{Hash: utreexo.Hash{21}, Remember: true},
				{Hash: utreexo.Hash{22}, Remember: false},
				{Hash: utreexo.Hash{23}, Remember: false},
				{Hash: utreexo.Hash{24}, Remember: false},
				{Hash: utreexo.Hash{25}, Remember: true},
				{Hash: utreexo.Hash{26}, Remember: false},
				{Hash: utreexo.Hash{27}, Remember: false},
				{Hash: utreexo.Hash{28}, Remember: false},
				{Hash: utreexo.Hash{29}, Remember: true},
				{Hash: utreexo.Hash{30}, Remember: false},
				{Hash: utreexo.Hash{31}, Remember: true},
			},
			dels: []utreexo.Hash{
				{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11},
				{12}, {13}, {14}, {15}, {16}, {17}, {18}, {19}, {20}, {21},
				{25}, {29}, {31},
			},
		},
		{
			adds: []utreexo.Leaf{{Hash: utreexo.Hash{32}, Remember: false}},
			dels: nil,
		},
	}

	ref := utreexo.NewAccumulator()
	for _, mod := range mods {
		require.NoError(t, applySingleModify(&ref, mod.adds, mod.dels))
	}

	for _, fullMode := range []bool{false, true} {
		p := New(WithFull(fullMode))
		for _, mod := range mods {
			require.NoError(t, applySingleModify(p, mod.adds, mod.dels))
			require.NoError(t, p.sanityCheck())
		}
		require.Equal(t, ref.GetRoots(), p.GetRoots())
	}
}

// TestLegacyPolnodeCalculateAndReadPosition mirrors TestCalculatePosition and
// TestReadPosition from utreexo/polnode_test.go (in row-63 coordinates).
func TestLegacyPolnodeCalculateAndReadPosition(t *testing.T) {
	t.Parallel()

	adds := []utreexo.Leaf{
		{Hash: utreexo.Hash{1}}, {Hash: utreexo.Hash{2}},
		{Hash: utreexo.Hash{3}}, {Hash: utreexo.Hash{4}},
		{Hash: utreexo.Hash{5}}, {Hash: utreexo.Hash{6}},
		{Hash: utreexo.Hash{7}}, {Hash: utreexo.Hash{8}},
	}
	to63 := func(treePos uint64) uint64 {
		return utreexo.TranslatePos(treePos, 3, DefaultForestRows)
	}

	cases := []struct {
		name     string
		dels     []utreexo.Hash
		expected map[utreexo.Hash]uint64
	}{
		{
			name: "no deletions",
			dels: nil,
			expected: map[utreexo.Hash]uint64{
				{1}: 0, {2}: 1, {3}: 2, {4}: 3,
				{5}: 4, {6}: 5, {7}: 6, {8}: 7,
			},
		},
		{
			name: "delete pos 0",
			dels: []utreexo.Hash{{1}},
			expected: map[utreexo.Hash]uint64{
				{2}: 8, {3}: 2, {4}: 3, {5}: 4,
				{6}: 5, {7}: 6, {8}: 7,
			},
		},
		{
			name: "delete pos 0,4,5,7",
			dels: []utreexo.Hash{{1}, {5}, {6}, {8}},
			expected: map[utreexo.Hash]uint64{
				{3}: 2, {4}: 3, {2}: 8, {7}: 13,
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := New(WithFull(true))
			require.NoError(t, p.Modify(adds, nil, utreexo.Proof{}))
			if len(tc.dels) > 0 {
				pr, err := p.Prove(tc.dels)
				require.NoError(t, err)
				require.NoError(t, p.Modify(nil, tc.dels, pr))
			}
			require.NoError(t, p.sanityCheck())

			for h, treePos := range tc.expected {
				want63 := to63(treePos)
				gotPos, ok := p.GetLeafPosition(h)
				require.True(t, ok)
				require.Equal(t, want63, gotPos)
				require.Equal(t, h, p.GetHash(want63))
			}
		})
	}
}

// TestLegacyGetLeafPositionAndMovedUp mirrors TestGetLeafPosition from pollard_test.go
// and TestMapPollardGetLeafPosition from mappollard_test.go.
func TestLegacyGetLeafPositionAndMovedUp(t *testing.T) {
	t.Parallel()

	t.Run("leaves_and_non_leaves", func(t *testing.T) {
		p := New(WithFull(true))
		leaves := make([]utreexo.Leaf, 10)
		for i := range leaves {
			leaves[i] = utreexo.Leaf{Hash: utreexo.Hash{uint8(i + 1)}}
		}
		require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))

		for i := 0; i < 10; i++ {
			pos, ok := p.GetLeafPosition(leaves[i].Hash)
			require.True(t, ok)
			require.Equal(t, uint64(i), pos)
		}
		nonLeaves := []utreexo.Hash{
			utreexo.ParentHash(utreexo.Hash{1}, utreexo.Hash{2}),
			utreexo.ParentHash(utreexo.Hash{3}, utreexo.Hash{4}),
			utreexo.ParentHash(utreexo.Hash{5}, utreexo.Hash{6}),
			utreexo.ParentHash(utreexo.Hash{7}, utreexo.Hash{8}),
			utreexo.ParentHash(utreexo.Hash{9}, utreexo.Hash{10}),
			utreexo.ParentHash(
				utreexo.ParentHash(utreexo.Hash{1}, utreexo.Hash{2}),
				utreexo.ParentHash(utreexo.Hash{3}, utreexo.Hash{4}),
			),
		}
		for _, h := range nonLeaves {
			_, ok := p.GetLeafPosition(h)
			require.False(t, ok, "non-leaf hash must return found=false")
		}
	})

	t.Run("moved_up_leaf_31", func(t *testing.T) {
		leaves := make([]utreexo.Leaf, 31)
		for i := range leaves {
			leaves[i] = utreexo.Leaf{Hash: sha256.Sum256([]byte{uint8(i)})}
		}
		p := New(WithFull(true))
		require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))

		del := []utreexo.Hash{leaves[1].Hash}
		pr, err := p.Prove(del)
		require.NoError(t, err)
		require.NoError(t, p.Modify(nil, del, pr))

		got, ok := p.GetLeafPosition(leaves[0].Hash)
		require.True(t, ok)
		require.Equal(t, utreexo.Parent(0, DefaultForestRows), got)
		require.Equal(t, leaves[0].Hash, p.GetHash(got))
	})
}

// TestLegacyFullVsNonFull mirrors TestFullMapPollard from mappollard_test.go.
func TestLegacyFullVsNonFull(t *testing.T) {
	t.Parallel()

	leaves := make([]utreexo.Leaf, 31)
	addHashes := make([]utreexo.Hash, 31)
	for i := range leaves {
		h := sha256.Sum256([]byte{uint8(i)})
		leaves[i] = utreexo.Leaf{Hash: h, Remember: false}
		addHashes[i] = h
	}

	full := New(WithFull(true))
	csn := New()
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, csn.Modify(leaves, nil, utreexo.Proof{}))

	proveHashes := []utreexo.Hash{leaves[0].Hash, leaves[1].Hash, leaves[2].Hash}
	pr, err := full.Prove(proveHashes)
	require.NoError(t, err)

	_, err = csn.Prove(proveHashes)
	require.Error(t, err, "non-full pollard must not prove unremembered leaves")

	var stump utreexo.Stump
	_, err = stump.Update(nil, addHashes, utreexo.Proof{})
	require.NoError(t, err)
	_, err = utreexo.Verify(stump, proveHashes, pr)
	require.NoError(t, err)
}

// TestLegacyGetMissingPositions mirrors TestGetMissingPositions from mappollard_test.go.
func TestLegacyGetMissingPositions(t *testing.T) {
	t.Parallel()

	tests := []struct {
		mods   []singleModify
		proves [][]uint64
	}{
		{
			mods: []singleModify{
				{
					adds: []utreexo.Leaf{
						{Hash: utreexo.Hash{1}, Remember: true},
						{Hash: utreexo.Hash{2}, Remember: false},
						{Hash: utreexo.Hash{3}, Remember: true},
						{Hash: utreexo.Hash{4}, Remember: false},
						{Hash: utreexo.Hash{5}, Remember: false},
						{Hash: utreexo.Hash{6}, Remember: true},
						{Hash: utreexo.Hash{7}, Remember: false},
						{Hash: utreexo.Hash{8}, Remember: false},
					},
				},
				{
					adds: []utreexo.Leaf{{Hash: utreexo.Hash{9}, Remember: false}},
					dels: []utreexo.Hash{{6}, {1}},
				},
			},
			proves: [][]uint64{
				{2},
				{8},
				{utreexo.TranslatePos(16, utreexo.TreeRows(9), DefaultForestRows)},
				{utreexo.TranslatePos(35, utreexo.TreeRows(9), DefaultForestRows)},
				{2, utreexo.TranslatePos(19, utreexo.TreeRows(9), DefaultForestRows)},
				{2, utreexo.TranslatePos(16, utreexo.TreeRows(9), DefaultForestRows), utreexo.TranslatePos(19, utreexo.TreeRows(9), DefaultForestRows)},
			},
		},
		{
			mods: []singleModify{
				{
					adds: []utreexo.Leaf{
						{Hash: utreexo.Hash{1}, Remember: true},
						{Hash: utreexo.Hash{2}, Remember: false},
						{Hash: utreexo.Hash{3}, Remember: false},
						{Hash: utreexo.Hash{4}, Remember: false},
						{Hash: utreexo.Hash{5}, Remember: false},
						{Hash: utreexo.Hash{6}, Remember: false},
						{Hash: utreexo.Hash{7}, Remember: false},
						{Hash: utreexo.Hash{8}, Remember: false},
					},
				},
			},
			proves: [][]uint64{{0}, {1}, {0, 1}, {2}, {5}, {5, 6}},
		},
	}

	for _, tc := range tests {
		p := New()
		mp := utreexo.NewMapPollard(false)
		for _, mod := range tc.mods {
			require.NoError(t, applySingleModify(p, mod.adds, mod.dels))
			require.NoError(t, applySingleModify(&mp, mod.adds, mod.dels))
		}
		require.NoError(t, p.sanityCheck())

		for _, targets := range tc.proves {
			missing := p.GetMissingPositions(targets)
			wantMissing := mp.GetMissingPositions(targets)
			if len(wantMissing) == 0 {
				require.Empty(t, missing, "targets=%v", targets)
				continue
			}
			require.Equal(t, wantMissing, missing, "targets=%v", targets)

			missingSet := make(map[uint64]struct{}, len(missing))
			for _, pos := range missing {
				require.True(t, inForest63(pos, p.GetNumLeaves()))
				_, dup := missingSet[pos]
				require.False(t, dup, "duplicate missing position %d", pos)
				missingSet[pos] = struct{}{}
			}

			needs, err := proofPositions63(targets, p.GetNumLeaves())
			require.NoError(t, err)
			for _, need := range needs {
				_, inMissing := missingSet[need]
				if p.GetHash(need) == emptyHash {
					require.True(t, inMissing, "missing pos %d not reported", need)
				} else {
					require.False(t, inMissing, "cached pos %d reported as missing", need)
				}
			}
		}
	}
}

// TestLegacyVerifyPartialProof mirrors TestVerifyPartialProof from mappollard_test.go.
func TestLegacyVerifyPartialProof(t *testing.T) {
	t.Parallel()

	mods := []singleModify{
		{
			adds: []utreexo.Leaf{
				{Hash: utreexo.Hash{0, 0xff}, Remember: true},
				{Hash: utreexo.Hash{1, 0xff}, Remember: false},
				{Hash: utreexo.Hash{2, 0xff}, Remember: true},
				{Hash: utreexo.Hash{3, 0xff}, Remember: false},
				{Hash: utreexo.Hash{4, 0xff}, Remember: true},
				{Hash: utreexo.Hash{5, 0xff}, Remember: true},
				{Hash: utreexo.Hash{6, 0xff}, Remember: false},
				{Hash: utreexo.Hash{7, 0xff}, Remember: false},
			},
		},
		{
			adds: []utreexo.Leaf{{Hash: utreexo.Hash{8, 0xff}, Remember: false}},
			dels: []utreexo.Hash{{4, 0xff}, {0, 0xff}},
		},
	}

	toProves := []struct {
		leafHashes []utreexo.Hash
		targets    []uint64
	}{
		{[]utreexo.Hash{{7, 0xff}}, []uint64{7}},
		{[]utreexo.Hash{{1, 0xff}}, []uint64{16}},
		{[]utreexo.Hash{{2, 0xff}}, []uint64{2}},
	}

	p := New()
	full := utreexo.NewAccumulator()
	for _, mod := range mods {
		require.NoError(t, applySingleModify(p, mod.adds, mod.dels))
		require.NoError(t, applySingleModify(&full, mod.adds, mod.dels))
	}
	require.NoError(t, p.sanityCheck())

	tr := utreexo.TreeRows(p.GetNumLeaves())
	for _, tp := range toProves {
		apiTargets := utreexo.TranslatePositions(tp.targets, tr, DefaultForestRows)
		missing := p.GetMissingPositions(apiTargets)
		hashes := make([]utreexo.Hash, len(missing))
		for i, pos := range missing {
			hashes[i] = full.GetHash(pos)
		}

		_, alreadyCached := p.GetLeafPosition(tp.leafHashes[0])

		require.NoError(t, p.VerifyPartialProof(apiTargets, tp.leafHashes, hashes, false))
		_, err := p.Prove(tp.leafHashes)
		if !alreadyCached {
			require.Error(t, err, "uncached leaf must not be provable after remember=false")
		}

		require.NoError(t, p.VerifyPartialProof(apiTargets, tp.leafHashes, hashes, true))
		require.NoError(t, p.sanityCheck())
		_, err = p.Prove(tp.leafHashes)
		require.NoError(t, err)
	}
}

// TestLegacySerializeSize mirrors TestSerializeSize from mappollard_test.go
// (up to 105,487 leaves with varying remember intervals).
func TestLegacySerializeSize(t *testing.T) {
	t.Parallel()

	tests := []struct {
		leafCount   int
		remInterval int
	}{
		{leafCount: 0, remInterval: 1},
		{leafCount: 1524, remInterval: 1},
		{leafCount: 1524, remInterval: 2},
		{leafCount: 1524, remInterval: 5},
		{leafCount: 1524, remInterval: 9},
		{leafCount: 105487, remInterval: 1},
		{leafCount: 105487, remInterval: 2},
		{leafCount: 105487, remInterval: 5},
		{leafCount: 105487, remInterval: 14},
	}

	for _, tc := range tests {
		p := New()
		leaves := make([]utreexo.Leaf, tc.leafCount)
		var buf8 [8]byte
		for i := range leaves {
			binary.LittleEndian.PutUint64(buf8[:], uint64(i))
			leaves[i] = utreexo.Leaf{
				Hash:     sha256.Sum256(buf8[:]),
				Remember: i%tc.remInterval == 0,
			}
		}
		require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
		require.NoError(t, p.sanityCheck())

		wantSize := p.SerializeSize()
		var buf bytes.Buffer
		written, err := p.WriteTo(&buf)
		require.NoError(t, err)
		require.Equal(t, int64(wantSize), written)

		readN, restored, err := RestoreFrom(&buf)
		require.NoError(t, err)
		require.Equal(t, written, readN)
		require.NoError(t, restored.sanityCheck())
		require.Equal(t, p.GetRoots(), restored.GetRoots())
		require.Equal(t, p.CachedLeaves(), restored.CachedLeaves())
	}
}

// TestLegacySimChainSuites mirrors FuzzModify, FuzzModifyChain, FuzzUndo,
// FuzzUndoChain, FuzzWriteAndRead, FuzzGetLeafPosition, FuzzMapPollardChain,
// FuzzMapPollardWriteAndRead, and FuzzMapPollardPrune from pollard_test.go and
// mappollard_test.go across all their seed vectors and additional cases.
func TestLegacySimChainSuites(t *testing.T) {
	t.Parallel()

	t.Run("FuzzModify_seeds", func(t *testing.T) {
		rng := rand.New(rand.NewSource(1))
		seeds := [][3]uint32{{8, 2, 3}, {6, 2, 5}, {31, 10, 17}, {1, 0, 1}}
		for _, s := range seeds {
			for _, fullMode := range []bool{false, true} {
				p := New(WithFull(fullMode))
				leaves, dels, delTargets := getAddsAndDels(rng, 0, s[0], s[2])
				require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
				pr, err := p.Prove(dels)
				require.NoError(t, err)
				require.Equal(t, delTargets, pr.Targets)

				modAdds, _, _ := getAddsAndDels(rng, uint32(p.GetNumLeaves()), s[1], 0)
				require.NoError(t, p.Modify(modAdds, dels, pr))
				require.NoError(t, p.sanityCheck())
			}
		}
	})

	t.Run("FuzzModifyChain_and_GetLeafPosition_and_WriteRead", func(t *testing.T) {
		sc := newSimChainWithSeed(0x07, 0x07)
		p := New(WithFull(true))
		ref := utreexo.NewAccumulator()

		for b := 0; b <= 100; b++ {
			adds, _, delHashes := sc.NextBlock(3)
			pr, err := p.Prove(delHashes)
			require.NoError(t, err)
			refPr, err := ref.Prove(delHashes)
			require.NoError(t, err)
			require.Equal(t, refPr, pr)

			require.NoError(t, p.Verify(delHashes, pr, false))
			require.NoError(t, p.Modify(adds, delHashes, pr))
			require.NoError(t, ref.Modify(adds, delHashes, pr))
			require.NoError(t, p.sanityCheck())
			require.Equal(t, ref.GetRoots(), p.GetRoots())
		}

		// Compare GetLeafPosition for every live leaf against utreexo.Pollard (translated to row-63).
		tr := p.GetTreeRows()
		for h := range p.leafMap {
			gotPos, ok := p.GetLeafPosition(h)
			require.True(t, ok)
			refPos, refOk := ref.GetLeafPosition(h)
			require.True(t, refOk)
			require.Equal(t, utreexo.TranslatePos(refPos, tr, DefaultForestRows), gotPos)
		}

		// WriteTo / corrupt / RestoreFrom.
		var buf bytes.Buffer
		w, err := p.WriteTo(&buf)
		require.NoError(t, err)
		require.Equal(t, int64(p.SerializeSize()), w)

		corrupt := append([]byte(nil), buf.Bytes()...)
		corrupt[0], corrupt[1] = 0xff, 0xff
		_, _, err = RestoreFrom(bytes.NewReader(corrupt))
		require.Error(t, err)

		r, restored, err := RestoreFrom(&buf)
		require.NoError(t, err)
		require.Equal(t, w, r)
		require.NoError(t, restored.sanityCheck())
		require.Equal(t, p.GetRoots(), restored.GetRoots())
		require.Equal(t, p.CachedLeaves(), restored.CachedLeaves())
	})

	t.Run("FuzzUndoChain_100_blocks_10block_reorgs", func(t *testing.T) {
		for _, fullMode := range []bool{false, true} {
			sc := newSimChainWithSeed(0x07, 0x07)
			p := New(WithFull(fullMode))
			full := utreexo.NewAccumulator()

			type undoItem struct {
				proof     utreexo.Proof
				hashes    []utreexo.Hash
				prevRoots []utreexo.Hash
				adds      []utreexo.Leaf
			}
			var undoData []undoItem

			for b := 0; b <= 100; b++ {
				adds, _, delHashes := sc.NextBlock(3)
				fullProof, err := full.Prove(delHashes)
				require.NoError(t, err)
				require.NoError(t, full.Modify(adds, delHashes, fullProof))

				require.NoError(t, p.Verify(delHashes, fullProof, true))
				bp, err := p.Prove(delHashes)
				require.NoError(t, err)
				require.Equal(t, fullProof, bp)
				for i, target := range bp.Targets {
					require.Equal(t, delHashes[i], p.GetHash(target))
				}

				beforeRoots := p.GetRoots()
				undoData = append(undoData, undoItem{
					proof: utreexo.Proof{
						Targets: append([]uint64(nil), bp.Targets...),
						Proof:   append([]utreexo.Hash(nil), bp.Proof...),
					},
					hashes:    append([]utreexo.Hash(nil), delHashes...),
					prevRoots: beforeRoots,
					adds:      adds,
				})

				require.NoError(t, p.Modify(adds, delHashes, bp))
				require.NoError(t, p.sanityCheck())

				// Undo the last 10 modifies and re-apply them, mirroring fuzzUndoChain.
				if b%10 == 9 {
					for i := 9; i >= 0; i-- {
						addHashes := make([]utreexo.Hash, len(undoData[i].adds))
						for j, a := range undoData[i].adds {
							addHashes[j] = a.Hash
						}
						require.NoError(t, p.Undo(addHashes, undoData[i].proof, undoData[i].hashes, undoData[i].prevRoots))
						require.NoError(t, p.sanityCheck())
						require.Equal(t, undoData[i].prevRoots, p.GetRoots())
					}
					for i := 0; i < 10; i++ {
						require.NoError(t, p.Modify(undoData[i].adds, undoData[i].hashes, undoData[i].proof))
						require.NoError(t, p.sanityCheck())
					}
					require.Equal(t, full.GetRoots(), p.GetRoots())
					undoData = undoData[:0]
				}
			}
		}
	})

	t.Run("FuzzMapPollardChain_50_blocks", func(t *testing.T) {
		sc := newSimChainWithSeed(0x07, 0x07)
		p := New()
		full := utreexo.NewAccumulator()

		for b := 0; b <= 50; b++ {
			adds, _, delHashes := sc.NextBlock(3)
			expectProof, err := full.Prove(delHashes)
			require.NoError(t, err)

			require.NoError(t, p.Verify(delHashes, expectProof, true))
			gotProof, err := p.Prove(delHashes)
			require.NoError(t, err)
			require.Equal(t, expectProof, gotProof)
			for _, target := range gotProof.Targets {
				require.NotEqual(t, utreexo.Hash{}, p.GetHash(target))
			}

			require.NoError(t, p.Modify(adds, delHashes, gotProof))
			require.NoError(t, full.Modify(adds, delHashes, gotProof))
			require.Equal(t, full.GetRoots(), p.GetRoots())
			require.NoError(t, p.sanityCheck())

			// Prove all currently cached leaves and compare with full accumulator.
			cached := make([]utreexo.Hash, 0, len(p.leafMap))
			for h := range p.leafMap {
				cached = append(cached, h)
			}
			cachedProof, err := p.Prove(cached)
			require.NoError(t, err)
			expectCached, err := full.Prove(cached)
			require.NoError(t, err)
			require.Equal(t, expectCached, cachedProof)

			// Exercise MakeProofFull on cachedProof.
			if len(cachedProof.Proof) > 0 && len(cachedProof.Targets) > 0 {
				haves := make([]bool, len(cachedProof.Proof))
				var supplied []utreexo.Hash
				for i, h := range cachedProof.Proof {
					if i%2 == 0 {
						haves[i] = true
						supplied = append(supplied, h)
					}
				}
				completed, err := p.MakeProofFull(cachedProof.Targets, haves, supplied)
				require.NoError(t, err)
				require.Equal(t, cachedProof, *completed)
			}
		}
	})

	t.Run("FuzzUndo_seeds", func(t *testing.T) {
		rng := rand.New(rand.NewSource(2))
		seeds := [][3]uint32{{8, 2, 3}, {6, 2, 5}, {20, 7, 13}, {1, 1, 1}}
		for _, s := range seeds {
			for _, fullMode := range []bool{false, true} {
				p := New(WithFull(fullMode))
				leaves, dels, _ := getAddsAndDels(rng, 0, s[0], s[2])
				require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
				beforeRoots := p.GetRoots()

				pr, err := p.Prove(dels)
				require.NoError(t, err)
				modAdds, _, _ := getAddsAndDels(rng, uint32(p.GetNumLeaves()), s[1], 0)
				modAddHashes := make([]utreexo.Hash, len(modAdds))
				for i, a := range modAdds {
					modAddHashes[i] = a.Hash
				}
				require.NoError(t, p.Modify(modAdds, dels, pr))
				require.NoError(t, p.sanityCheck())

				require.NoError(t, p.Undo(modAddHashes, pr, dels, beforeRoots))
				require.NoError(t, p.sanityCheck())
				require.Equal(t, beforeRoots, p.GetRoots())
			}
		}
	})

	t.Run("FuzzMapPollardWriteAndRead", func(t *testing.T) {
		sc := newSimChainWithSeed(0x07, 0x07)
		p := New()
		for b := 0; b <= 20; b++ {
			adds, durations, delHashes := sc.NextBlock(3)
			for i, d := range durations {
				if d != 0 {
					adds[i].Remember = true
				}
			}
			pr, err := p.Prove(delHashes)
			require.NoError(t, err)
			require.NoError(t, p.Modify(adds, delHashes, pr))
		}
		require.NoError(t, p.sanityCheck())

		var buf bytes.Buffer
		w, err := p.WriteTo(&buf)
		require.NoError(t, err)
		require.Equal(t, int64(p.SerializeSize()), w)

		r, restored, err := RestoreFrom(&buf)
		require.NoError(t, err)
		require.Equal(t, w, r)
		require.NoError(t, restored.sanityCheck())
		require.Equal(t, p.GetRoots(), restored.GetRoots())
		require.Equal(t, p.CachedLeaves(), restored.CachedLeaves())
	})

	t.Run("FuzzMapPollardPrune", func(t *testing.T) {
		rng := rand.New(rand.NewSource(99))
		cases := [][3]uint32{{3, 4, 1}, {16, 5, 4}, {32, 9, 11}}
		for _, tc := range cases {
			leaves, delHashes, _ := getAddsAndDels(rng, 0, tc[0], tc[2])
			// Remember ~half of leaves in addition to delHashes.
			for i := range leaves {
				if i%2 == 0 {
					leaves[i].Remember = true
				}
			}
			p := New()
			require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
			pr, err := p.Prove(delHashes)
			require.NoError(t, err)
			modAdds, _, _ := getAddsAndDels(rng, uint32(p.GetNumLeaves()), tc[1], 0)
			for i := range modAdds {
				modAdds[i].Remember = true
			}
			require.NoError(t, p.Modify(modAdds, delHashes, pr))

			var toPrune, kept []utreexo.Hash
			var prunedPos, keptPos []uint64
			for h := range p.leafMap {
				pos, ok := p.GetLeafPosition(h)
				require.True(t, ok)
				if rng.Intn(2) == 0 {
					toPrune = append(toPrune, h)
					prunedPos = append(prunedPos, pos)
				} else {
					kept = append(kept, h)
					keptPos = append(keptPos, pos)
				}
			}
			require.NoError(t, p.Prune(toPrune))
			require.NoError(t, p.sanityCheck())

			keptProof, err := p.Prove(kept)
			require.NoError(t, err)
			require.NoError(t, p.Verify(kept, keptProof, false))

			// Any proof position needed ONLY by pruned leaves (and not a kept target,
			// kept ancestor, or kept proof sibling) must be pruned!
			tr := p.GetTreeRows()
			prunedTreePos := utreexo.TranslatePositions(prunedPos, DefaultForestRows, tr)
			keptTreePos := utreexo.TranslatePositions(keptPos, DefaultForestRows, tr)
			slices.Sort(prunedTreePos)
			slices.Sort(keptTreePos)
			prunedProofPos, _ := utreexo.ProofPositions(prunedTreePos, p.GetNumLeaves(), tr)
			keptProofPos, keptCompPos := utreexo.ProofPositions(keptTreePos, p.GetNumLeaves(), tr)
			stillNeeded := make(map[uint64]struct{}, len(keptTreePos)+len(keptProofPos)+len(keptCompPos))
			for _, pos := range keptTreePos {
				stillNeeded[pos] = struct{}{}
			}
			for _, pos := range keptProofPos {
				stillNeeded[pos] = struct{}{}
			}
			for _, pos := range keptCompPos {
				stillNeeded[pos] = struct{}{}
			}
			for _, pos := range prunedProofPos {
				if _, keep := stillNeeded[pos]; keep {
					continue
				}
				pos63 := utreexo.TranslatePos(pos, tr, DefaultForestRows)
				require.Equal(t, utreexo.Hash{}, p.GetHash(pos63),
					"unneeded proof pos %d should have been pruned", pos)
			}
		}
	})
}
