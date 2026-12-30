package pollard

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math"
	"math/bits"
	"math/rand"
	"sync"
	"testing"
	"unsafe"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

func testHash(seed uint64) utreexo.Hash {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], seed)
	return utreexo.Hash(sha256.Sum256(buf[:]))
}

func testLeaves(start, count uint64, rememberFn func(i uint64) bool) []utreexo.Leaf {
	out := make([]utreexo.Leaf, count)
	for i := uint64(0); i < count; i++ {
		rem := false
		if rememberFn != nil {
			rem = rememberFn(i)
		}
		out[i] = utreexo.Leaf{
			Hash:     testHash(start + i + 1),
			Remember: rem,
		}
	}
	return out
}

// sanityCheck exhaustively checks every structural, Merkle, pruning, leafMap,
// and arena invariant of p.
func (p *Pollard) sanityCheck() error {
	p.mu.RLock()
	defer p.mu.RUnlock()

	wantRoots := bits.OnesCount64(p.numLeaves)
	if len(p.roots) != wantRoots {
		return fmt.Errorf("roots len %d != popcount(numLeaves=%d) %d",
			len(p.roots), p.numLeaves, wantRoots)
	}

	visited := make(map[nodeIdx]struct{}, p.arena.liveCount)
	remembered := make(map[utreexo.Hash]nodeIdx, len(p.leafMap))

	var checkSubtree func(u, expectedParent nodeIdx, depth, maxDepth uint8) error
	checkSubtree = func(u, expectedParent nodeIdx, depth, maxDepth uint8) error {
		if depth > maxDepth {
			return fmt.Errorf("node %d exceeded maxDepth %d", u, maxDepth)
		}
		if _, dup := visited[u]; dup {
			return fmt.Errorf("node %d visited twice (cycle or aliasing)", u)
		}
		visited[u] = struct{}{}

		un := p.arena.nodeAt(u)
		if un.isFree() {
			return fmt.Errorf("reachable node %d is marked free", u)
		}
		if un.hash == emptyHash {
			return fmt.Errorf("reachable node %d has empty hash", u)
		}
		if un.parent != expectedParent {
			return fmt.Errorf("node %d parent=%d, want %d", u, un.parent, expectedParent)
		}
		if (un.left == noNode) != (un.right == noNode) {
			return fmt.Errorf("node %d half-children: left=%d right=%d", u, un.left, un.right)
		}

		if un.isDeadEnd() {
			if p.full && !un.isRemembered() {
				return fmt.Errorf("full pollard has unremembered dead-end node %d", u)
			}
			if un.isRemembered() {
				if _, dup := remembered[un.hash]; dup {
					return fmt.Errorf("duplicate remembered leaf hash %s", un.hash)
				}
				remembered[un.hash] = u
			}
			return nil
		}

		if un.isRemembered() {
			return fmt.Errorf("internal node %d has flagRemember set", u)
		}

		ln := p.arena.nodeAt(un.left)
		rn := p.arena.nodeAt(un.right)
		if !ln.isRemembered() && !rn.isRemembered() && ln.isDeadEnd() && rn.isDeadEnd() {
			return fmt.Errorf("node %d has prunable children (%d, %d)", u, un.left, un.right)
		}

		if err := checkSubtree(un.left, u, depth+1, maxDepth); err != nil {
			return err
		}
		if err := checkSubtree(un.right, u, depth+1, maxDepth); err != nil {
			return err
		}

		wantHash := utreexo.ParentHash(p.arena.nodeAt(un.left).hash, p.arena.nodeAt(un.right).hash)
		if un.hash != wantHash {
			return fmt.Errorf("node %d hash mismatch: got %s, want %s", u, un.hash, wantHash)
		}
		return nil
	}

	rootIdx := 0
	for row := 63; row >= 0; row-- {
		if (p.numLeaves>>uint(row))&1 == 0 {
			continue
		}
		r := p.roots[rootIdx]
		if r != noNode {
			if err := checkSubtree(r, noNode, 0, uint8(row)); err != nil {
				return fmt.Errorf("root[%d] (row %d): %w", rootIdx, row, err)
			}
		}
		rootIdx++
	}

	if uint32(len(visited)) != p.arena.liveCount {
		return fmt.Errorf("arena leak: visited %d live nodes, arena.liveCount=%d",
			len(visited), p.arena.liveCount)
	}

	if len(remembered) != len(p.leafMap) {
		return fmt.Errorf("leafMap count %d != remembered nodes %d", len(p.leafMap), len(remembered))
	}
	for h, idx := range remembered {
		gotIdx, ok := p.leafMap[h]
		if !ok || gotIdx != idx {
			return fmt.Errorf("leafMap[%s]=%d (ok=%v), want %d", h, gotIdx, ok, idx)
		}
		pos, ok := p.nodePositionLocked(idx)
		if !ok {
			return fmt.Errorf("nodePositionLocked failed for remembered node %d", idx)
		}
		if gotH := p.getHashLocked(pos); gotH != h {
			return fmt.Errorf("getHash(%d)=%s, want remembered leaf %s", pos, gotH, h)
		}
	}

	// Verify free list has no cycles and every free-list entry is marked flagFree.
	seenFree := make(map[nodeIdx]struct{})
	for cur := p.arena.freeHead; cur != noNode; {
		if _, dup := seenFree[cur]; dup {
			return fmt.Errorf("cycle in arena free list at %d", cur)
		}
		seenFree[cur] = struct{}{}
		n := p.arena.nodeAt(cur)
		if !n.isFree() {
			return fmt.Errorf("free list node %d missing flagFree", cur)
		}
		cur = n.parent
	}
	if uint32(len(seenFree))+p.arena.liveCount+1 != uint32(p.arena.nextIdx) && p.arena.nextIdx > 0 {
		return fmt.Errorf("arena accounting mismatch: live=%d free=%d nextIdx=%d",
			p.arena.liveCount, len(seenFree), p.arena.nextIdx)
	}

	return nil
}

func TestNodeSizeIs48Bytes(t *testing.T) {
	t.Parallel()
	require.Equal(t, uintptr(48), unsafe.Sizeof(node{}))
}

// TestPromptExampleSparseTree exercises the exact 8-leaf tree from the prompt
// with only leaf 00 cached, verifying minimal node storage, Prove, Modify, and Undo.
func TestPromptExampleSparseTree(t *testing.T) {
	t.Parallel()

	leaves := testLeaves(0, 8, func(i uint64) bool { return i == 0 })
	p := New()
	full := New(WithFull(true))

	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, p.sanityCheck())
	require.NoError(t, full.sanityCheck())

	// Only the 7 spine+sibling nodes (14, 12, 13, 08, 09, 00, 01) should exist.
	require.Equal(t, 1, p.CachedLeaves())
	require.Equal(t, 7, p.NodeCount())
	require.Equal(t, full.GetRoots(), p.GetRoots())

	// Check cached vs uncached positions in row-63 space.
	to63 := func(treePos uint64) uint64 {
		return utreexo.TranslatePos(treePos, 3, DefaultForestRows)
	}
	for _, cached := range []uint64{0, 1, 8, 9, 12, 13, 14} {
		require.Equal(t, full.GetHash(to63(cached)), p.GetHash(to63(cached)), "pos %d should be cached", cached)
	}
	for _, uncached := range []uint64{2, 3, 4, 5, 6, 7, 10, 11} {
		require.Equal(t, utreexo.Hash{}, p.GetHash(to63(uncached)), "pos %d should NOT be cached", uncached)
	}

	// Prove leaf 00 from sparse pollard and compare with full pollard.
	proof0, err := p.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	fullProof0, err := full.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	require.Equal(t, fullProof0, proof0)
	require.NoError(t, p.Verify([]utreexo.Hash{leaves[0].Hash}, proof0, false))

	// Case 1: Delete uncached leaf 05 -> node 13 updates in place, 00 stays cached.
	prevRoots := p.GetRoots()
	del5 := []utreexo.Hash{leaves[5].Hash}
	proof5, err := full.Prove(del5)
	require.NoError(t, err)
	require.NoError(t, p.Modify(nil, del5, proof5))
	require.NoError(t, full.Modify(nil, del5, proof5))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, full.GetRoots(), p.GetRoots())
	require.Equal(t, 7, p.NodeCount())

	p0After5, err := p.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	fp0After5, err := full.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	require.Equal(t, fp0After5, p0After5)

	// Undo deleting 05.
	require.NoError(t, p.Undo(nil, proof5, del5, prevRoots))
	require.NoError(t, full.Undo(nil, proof5, del5, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())
	require.Equal(t, 7, p.NodeCount())

	// Case 2: Delete entire uncached right half [04,05,06,07] -> 12 moves up to root!
	delRight := []utreexo.Hash{leaves[4].Hash, leaves[5].Hash, leaves[6].Hash, leaves[7].Hash}
	proofRight, err := full.Prove(delRight)
	require.NoError(t, err)
	require.NoError(t, p.Modify(nil, delRight, proofRight))
	require.NoError(t, full.Modify(nil, delRight, proofRight))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, full.GetRoots(), p.GetRoots())
	require.Equal(t, 5, p.NodeCount()) // 12 (root), 08, 09, 00, 01

	pos0, ok := p.GetLeafPosition(leaves[0].Hash)
	require.True(t, ok)
	fpos0, ok := full.GetLeafPosition(leaves[0].Hash)
	require.True(t, ok)
	require.Equal(t, fpos0, pos0)

	// Undo deleting right half -> 00 moves back down with 13 restored!
	require.NoError(t, p.Undo(nil, proofRight, delRight, prevRoots))
	require.NoError(t, full.Undo(nil, proofRight, delRight, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())
	require.Equal(t, 7, p.NodeCount())
	p0Restored, err := p.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	require.Equal(t, fullProof0, p0Restored)

	// Case 3: Delete leaf 00 itself -> entire tree collapses to just 1 root node!
	require.NoError(t, p.Modify(nil, []utreexo.Hash{leaves[0].Hash}, fullProof0))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 0, p.CachedLeaves())
	require.Equal(t, 1, p.NodeCount())
}

func TestEmptyAndSingleLeafEdgeCases(t *testing.T) {
	t.Parallel()

	p := New()
	require.Equal(t, uint64(0), p.GetNumLeaves())
	require.Equal(t, uint8(0), p.GetTreeRows())
	require.Empty(t, p.GetRoots())
	require.Equal(t, utreexo.Hash{}, p.GetHash(0))
	_, ok := p.GetLeafPosition(testHash(1))
	require.False(t, ok)
	require.NoError(t, p.sanityCheck())

	// Empty Prove/Verify/Modify/Undo are no-ops.
	pr, err := p.Prove(nil)
	require.NoError(t, err)
	require.Equal(t, utreexo.Proof{}, pr)
	require.NoError(t, p.Verify(nil, utreexo.Proof{}, false))
	require.NoError(t, p.Modify(nil, nil, utreexo.Proof{}))
	require.NoError(t, p.Undo(nil, utreexo.Proof{}, nil, nil))
	require.NoError(t, p.sanityCheck())

	// Add 1 remembered leaf -> it is the sole root.
	h1 := testHash(1)
	require.NoError(t, p.Modify([]utreexo.Leaf{{Hash: h1, Remember: true}}, nil, utreexo.Proof{}))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, []utreexo.Hash{h1}, p.GetRoots())
	pos, ok := p.GetLeafPosition(h1)
	require.True(t, ok)
	require.Equal(t, uint64(0), pos)

	pr1, err := p.Prove([]utreexo.Hash{h1})
	require.NoError(t, err)
	require.Equal(t, []uint64{0}, pr1.Targets)
	require.Empty(t, pr1.Proof)
	require.NoError(t, p.Verify([]utreexo.Hash{h1}, pr1, false))

	// Delete the sole leaf -> zombie empty root!
	prevRoots := p.GetRoots()
	require.NoError(t, p.Modify(nil, []utreexo.Hash{h1}, pr1))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, []utreexo.Hash{{}}, p.GetRoots())
	require.Equal(t, 0, p.CachedLeaves())
	require.Equal(t, 0, p.NodeCount())

	// Undo deleting the sole leaf (with UndoAndRemember so h1 comes back remembered).
	require.NoError(t, p.UndoAndRemember(nil, pr1, []utreexo.Hash{h1}, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())
	require.Equal(t, 1, p.CachedLeaves())

	// Delete h1 AND add h2 in one Modify (h2 moves up over zombie root 0 -> pos Parent(0,63)).
	h2 := testHash(2)
	require.NoError(t, p.Modify([]utreexo.Leaf{{Hash: h2, Remember: true}}, []utreexo.Hash{h1}, pr1))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, []utreexo.Hash{h2}, p.GetRoots())
	pos2, ok := p.GetLeafPosition(h2)
	require.True(t, ok)
	require.Equal(t, utreexo.Parent(0, DefaultForestRows), pos2)

	// Undo that combined delete+add!
	require.NoError(t, p.Undo([]utreexo.Hash{h2}, pr1, []utreexo.Hash{h1}, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())
	require.Equal(t, 0, p.CachedLeaves()) // h2 evicted, h1 not newly remembered by Undo
	require.Equal(t, 1, p.NodeCount())
}

func TestEmptyLeafAddsAndUndo(t *testing.T) {
	t.Parallel()

	p := New()
	var stump utreexo.Stump

	// Mix real leaves (some remembered) and empty (pre-deleted / SwiftSync) leaves.
	h1, h2, h3, h4, h5 := testHash(1), testHash(2), testHash(3), testHash(4), testHash(5)
	batch1 := []utreexo.Leaf{
		{Hash: h1, Remember: true},
		{Hash: utreexo.Hash{}, Remember: false},
		{Hash: h2, Remember: false},
		{Hash: h3, Remember: true},
		{Hash: utreexo.Hash{}, Remember: false},
	}
	batch1Hashes := make([]utreexo.Hash, len(batch1))
	for i, l := range batch1 {
		batch1Hashes[i] = l.Hash
	}

	require.NoError(t, p.Modify(batch1, nil, utreexo.Proof{}))
	stump.Add(batch1Hashes)
	require.NoError(t, p.sanityCheck())
	require.Equal(t, stump.Roots, p.GetRoots())

	// Prove both remembered leaves h1 and h3 against stump.
	pr, err := p.Prove([]utreexo.Hash{h1, h3})
	require.NoError(t, err)
	_, err = utreexo.Verify(stump, []utreexo.Hash{h1, h3}, pr)
	require.NoError(t, err)

	// Add a second batch with more empty adds over existing cached & zombie roots.
	prevRoots := p.GetRoots()
	batch2 := []utreexo.Leaf{
		{Hash: utreexo.Hash{}},
		{Hash: h4, Remember: true},
		{Hash: utreexo.Hash{}},
		{Hash: h5, Remember: false},
	}
	batch2Hashes := make([]utreexo.Hash, len(batch2))
	for i, l := range batch2 {
		batch2Hashes[i] = l.Hash
	}
	require.NoError(t, p.Modify(batch2, nil, utreexo.Proof{}))
	stump2 := utreexo.Stump{Roots: append([]utreexo.Hash(nil), stump.Roots...), NumLeaves: stump.NumLeaves}
	stump2.Add(batch2Hashes)
	require.NoError(t, p.sanityCheck())
	require.Equal(t, stump2.Roots, p.GetRoots())

	// Undo batch2 and confirm h1 & h3 remain cached and provable!
	require.NoError(t, p.Undo(batch2Hashes, utreexo.Proof{}, nil, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, stump.Roots, p.GetRoots())
	require.Equal(t, 2, p.CachedLeaves())
	prAfter, err := p.Prove([]utreexo.Hash{h1, h3})
	require.NoError(t, err)
	require.Equal(t, pr, prAfter)
}

func TestUndoWithCachedLeavesNestedMoveUpsAndPostConnectCache(t *testing.T) {
	t.Parallel()

	// Build 8-leaf tree with leaves 00 and 03 cached.
	leaves := testLeaves(0, 8, func(i uint64) bool { return i == 0 || i == 3 })
	p := New()
	full := New(WithFull(true))
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))

	prevRoots := p.GetRoots()
	proof3Before, err := p.Prove([]utreexo.Hash{leaves[3].Hash})
	require.NoError(t, err)

	// Block deletes [00, 01, 02] (03 moves up TWO levels from row 0 to row 2!) and adds [08, 09].
	dels := []utreexo.Hash{leaves[0].Hash, leaves[1].Hash, leaves[2].Hash}
	delProof, err := full.Prove(dels)
	require.NoError(t, err)
	adds := testLeaves(8, 2, func(i uint64) bool { return i == 1 }) // cache 09

	require.NoError(t, p.Modify(adds, dels, delProof))
	require.NoError(t, full.Modify(adds, dels, delProof))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, full.GetRoots(), p.GetRoots())

	// Also cache leaf 06 (which existed BEFORE the block!) AND leaf 08 (added IN the block!)
	// AFTER the block connected, simulating mempool txs arriving before a reorg.
	postCacheHashes := []utreexo.Hash{leaves[6].Hash, adds[0].Hash}
	postCacheProof, err := full.Prove(postCacheHashes)
	require.NoError(t, err)
	require.NoError(t, p.Verify(postCacheHashes, postCacheProof, true))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 4, p.CachedLeaves()) // 03, 06, 08, 09

	// Now reorg! Undo the block.
	addHashes := []utreexo.Hash{adds[0].Hash, adds[1].Hash}
	require.NoError(t, p.Undo(addHashes, delProof, dels, prevRoots))
	require.NoError(t, full.Undo(addHashes, delProof, dels, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.NoError(t, full.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())

	// Leaves 08 and 09 (from undone block) MUST be evicted; 03 and 06 MUST remain cached!
	require.Equal(t, 2, p.CachedLeaves())
	_, ok := p.GetLeafPosition(adds[0].Hash)
	require.False(t, ok)
	_, ok = p.GetLeafPosition(adds[1].Hash)
	require.False(t, ok)

	proof3After, err := p.Prove([]utreexo.Hash{leaves[3].Hash})
	require.NoError(t, err)
	require.Equal(t, proof3Before, proof3After)

	proof6After, err := p.Prove([]utreexo.Hash{leaves[6].Hash})
	require.NoError(t, err)
	fullProof6, err := full.Prove([]utreexo.Hash{leaves[6].Hash})
	require.NoError(t, err)
	require.Equal(t, fullProof6, proof6After)

	// Re-apply and test UndoAndRemember: deleted leaves [00,01,02] should also be cached!
	require.NoError(t, p.Modify(adds, dels, delProof))
	require.NoError(t, full.Modify(adds, dels, delProof))
	require.NoError(t, p.UndoAndRemember(addHashes, delProof, dels, prevRoots))
	require.NoError(t, full.Undo(addHashes, delProof, dels, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 5, p.CachedLeaves()) // 00, 01, 02, 03, 06

	allFive := []utreexo.Hash{leaves[0].Hash, leaves[1].Hash, leaves[2].Hash, leaves[3].Hash, leaves[6].Hash}
	gotFive, err := p.Prove(allFive)
	require.NoError(t, err)
	wantFive, err := full.Prove(allFive)
	require.NoError(t, err)
	require.Equal(t, wantFive, gotFive)
}

func TestUndoRootsOnlyNoMemoryLeak(t *testing.T) {
	t.Parallel()

	p := New()
	full := New(WithFull(true))

	leaves := testLeaves(0, 100, nil) // none remembered
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))
	require.Equal(t, 0, p.CachedLeaves())
	require.Equal(t, bits.OnesCount64(100), p.NodeCount())

	prevRoots := p.GetRoots()
	dels := make([]utreexo.Hash, 40)
	for i := range dels {
		dels[i] = leaves[i*2].Hash
	}
	pr, err := full.Prove(dels)
	require.NoError(t, err)
	adds := testLeaves(100, 35, nil)
	addHashes := make([]utreexo.Hash, len(adds))
	for i, a := range adds {
		addHashes[i] = a.Hash
	}

	require.NoError(t, p.Modify(adds, dels, pr))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 0, p.CachedLeaves())
	require.LessOrEqual(t, p.NodeCount(), bits.OnesCount64(135))

	require.NoError(t, p.Undo(addHashes, pr, dels, prevRoots))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, prevRoots, p.GetRoots())
	require.Equal(t, 0, p.CachedLeaves())
	require.Equal(t, bits.OnesCount64(100), p.NodeCount())
}

func TestErrorAtomicity(t *testing.T) {
	t.Parallel()

	leaves := testLeaves(0, 16, func(i uint64) bool { return i%3 == 0 })
	p := New()
	full := New(WithFull(true))
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))

	snapshot := func() ([]byte, error) {
		var buf bytes.Buffer
		_, err := p.WriteTo(&buf)
		return buf.Bytes(), err
	}
	beforeBytes, err := snapshot()
	require.NoError(t, err)

	assertUnchanged := func(name string) {
		t.Helper()
		require.NoError(t, p.sanityCheck(), name)
		afterBytes, err := snapshot()
		require.NoError(t, err, name)
		require.Equal(t, beforeBytes, afterBytes, "pollard mutated on failed %s", name)
	}

	validProof, err := full.Prove([]utreexo.Hash{leaves[1].Hash})
	require.NoError(t, err)

	// 1. Verify tampered proof with remember=true must fail and leave state unchanged.
	badProof := utreexo.Proof{
		Targets: append([]uint64(nil), validProof.Targets...),
		Proof:   append([]utreexo.Hash(nil), validProof.Proof...),
	}
	badProof.Proof[0][0] ^= 0xff
	require.Error(t, p.Verify([]utreexo.Hash{leaves[1].Hash}, badProof, true))
	assertUnchanged("Verify tampered proof")

	// 2. Trailing extra proof hash.
	extraProof := utreexo.Proof{
		Targets: append([]uint64(nil), validProof.Targets...),
		Proof:   append(append([]utreexo.Hash(nil), validProof.Proof...), testHash(999)),
	}
	require.Error(t, p.Verify([]utreexo.Hash{leaves[1].Hash}, extraProof, true))
	assertUnchanged("Verify trailing proof hash")

	// 3. Duplicate targets.
	dupProof := utreexo.Proof{Targets: []uint64{1, 1}, Proof: validProof.Proof}
	require.Error(t, p.Verify([]utreexo.Hash{leaves[1].Hash, leaves[1].Hash}, dupProof, true))
	assertUnchanged("Verify duplicate targets")

	// 4. Out-of-range / adversarial targets.
	for _, badPos := range []uint64{16, 100, math.MaxUint64, (uint64(1) << 63) | 8, startPositionAtRow63(14)} {
		require.Error(t, p.Verify([]utreexo.Hash{leaves[1].Hash}, utreexo.Proof{Targets: []uint64{badPos}}, true))
		require.Equal(t, utreexo.Hash{}, p.GetHash(badPos))
	}
	assertUnchanged("Verify adversarial targets")

	// 5. Overlapping ancestor/descendant targets (pos 0 and its parent Parent(0,63)).
	parent0 := utreexo.Parent(0, DefaultForestRows)
	overlapProof := utreexo.Proof{Targets: []uint64{0, parent0}, Proof: validProof.Proof}
	require.Error(t, p.Verify([]utreexo.Hash{leaves[0].Hash, testHash(888)}, overlapProof, true))
	assertUnchanged("Verify overlapping ancestor target")

	// 6. Modify with duplicate remembered add hash.
	require.Error(t, p.Modify([]utreexo.Leaf{{Hash: leaves[0].Hash, Remember: true}}, nil, utreexo.Proof{}))
	assertUnchanged("Modify duplicate remembered add")

	// 7. Modify with mismatched cached target hash.
	wrongDelProof, err := full.Prove([]utreexo.Hash{leaves[0].Hash})
	require.NoError(t, err)
	require.Error(t, p.Modify(nil, []utreexo.Hash{testHash(7777)}, wrongDelProof))
	assertUnchanged("Modify mismatched cached target hash")

	// 8. Undo with wrong prevRoots or too many prevAdds.
	wrongRoots := p.GetRoots()
	wrongRoots[0][0] ^= 1
	require.Error(t, p.Undo(nil, utreexo.Proof{}, nil, wrongRoots))
	assertUnchanged("Undo wrong prevRoots")
	require.Error(t, p.Undo(make([]utreexo.Hash, 17), utreexo.Proof{}, nil, nil))
	assertUnchanged("Undo too many prevAdds")
}

func TestPruneAndArenaCompaction(t *testing.T) {
	t.Parallel()

	// Add 10,000 leaves, all remembered -> big arena.
	const n = 10000
	leaves := testLeaves(0, n, func(uint64) bool { return true })
	p := New()
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, n, p.CachedLeaves())
	slabsAtPeak := len(p.arena.slabs)
	require.Greater(t, slabsAtPeak, 10)

	// Prune all except 10 leaves -> auto-compaction must shrink slabs!
	toPrune := make([]utreexo.Hash, 0, n-10)
	kept := make([]utreexo.Hash, 0, 10)
	for i, l := range leaves {
		if i%1000 == 0 {
			kept = append(kept, l.Hash)
		} else {
			toPrune = append(toPrune, l.Hash)
		}
	}
	require.NoError(t, p.Prune(toPrune))
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 10, p.CachedLeaves())
	require.Less(t, len(p.arena.slabs), slabsAtPeak/4, "expected auto-compaction to release slabs")

	// Remaining 10 leaves must still produce a valid proof!
	pr, err := p.Prove(kept)
	require.NoError(t, err)
	require.NoError(t, p.Verify(kept, pr, false))

	// PruneAll drops everything except the roots.
	p.PruneAll()
	require.NoError(t, p.sanityCheck())
	require.Equal(t, 0, p.CachedLeaves())
	require.Equal(t, bits.OnesCount64(n), p.NodeCount())

	// Full mode ignores Prune and PruneAll.
	pf := New(WithFull(true))
	require.NoError(t, pf.Modify(leaves[:64], nil, utreexo.Proof{}))
	require.NoError(t, pf.Prune([]utreexo.Hash{leaves[0].Hash}))
	pf.PruneAll()
	require.Equal(t, 64, pf.CachedLeaves())
	require.NoError(t, pf.sanityCheck())
}

func TestPartialProofHelpers(t *testing.T) {
	t.Parallel()

	leaves := testLeaves(0, 16, func(i uint64) bool { return i == 0 || i == 2 || i == 5 })
	p := New()
	full := New(WithFull(true))
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(leaves, nil, utreexo.Proof{}))

	// Delete leaf 0 and leaf 4 so surviving leaves move up to higher rows.
	dels := []utreexo.Hash{leaves[0].Hash, leaves[4].Hash}
	delProof, err := full.Prove(dels)
	require.NoError(t, err)
	add1 := testLeaves(16, 1, nil)
	require.NoError(t, p.Modify(add1, dels, delProof))
	require.NoError(t, full.Modify(add1, dels, delProof))
	require.NoError(t, p.sanityCheck())

	// Query missing positions for uncached leaves 1 (moved up!), 7, and 16.
	wantHashes := []utreexo.Hash{leaves[1].Hash, leaves[7].Hash, add1[0].Hash}
	fullProof, err := full.Prove(wantHashes)
	require.NoError(t, err)

	missing := p.GetMissingPositions(fullProof.Targets)
	missingHashes := make([]utreexo.Hash, len(missing))
	for i, pos := range missing {
		require.Equal(t, utreexo.Hash{}, p.GetHash(pos))
		missingHashes[i] = full.GetHash(pos)
		require.NotEqual(t, utreexo.Hash{}, missingHashes[i])
	}

	// VerifyPartialProof with remember=false succeeds without caching.
	require.NoError(t, p.VerifyPartialProof(fullProof.Targets, wantHashes, missingHashes, false))
	_, err = p.Prove(wantHashes)
	require.Error(t, err)

	// VerifyPartialProof with remember=true caches them so Prove now succeeds!
	require.NoError(t, p.VerifyPartialProof(fullProof.Targets, wantHashes, missingHashes, true))
	require.NoError(t, p.sanityCheck())
	gotProof, err := p.Prove(wantHashes)
	require.NoError(t, err)
	require.Equal(t, fullProof, gotProof)

	// MakeProofFull completes a partially supplied proof from the Pollard cache.
	haves := make([]bool, len(fullProof.Proof))
	supplied := make([]utreexo.Hash, 0, len(fullProof.Proof))
	for i, h := range fullProof.Proof {
		if i%2 == 0 {
			haves[i] = true
			supplied = append(supplied, h)
		}
	}
	completed, err := p.MakeProofFull(fullProof.Targets, haves, supplied)
	require.NoError(t, err)
	require.Equal(t, fullProof, *completed)
}

func TestSerializeRoundTripBackToBackAndCorruption(t *testing.T) {
	t.Parallel()

	// Create two distinct Pollards: one partially cached with zombie roots, one full.
	p1 := New()
	full1 := New(WithFull(true))
	leaves := testLeaves(0, 29, func(i uint64) bool { return i%4 == 0 })
	require.NoError(t, p1.Modify(leaves, nil, utreexo.Proof{}))
	require.NoError(t, full1.Modify(leaves, nil, utreexo.Proof{}))

	// Delete the entire 4-leaf root (indices 24..27) to create a zombie root!
	dels := []utreexo.Hash{leaves[24].Hash, leaves[25].Hash, leaves[26].Hash, leaves[27].Hash}
	pr, err := full1.Prove(dels)
	require.NoError(t, err)
	require.NoError(t, p1.Modify(nil, dels, pr))
	require.NoError(t, full1.Modify(nil, dels, pr))
	require.NoError(t, p1.sanityCheck())
	require.NoError(t, full1.sanityCheck())

	// Write BOTH back-to-back into a single buffer to verify ReadFrom never over-reads!
	var buf bytes.Buffer
	w1, err := p1.WriteTo(&buf)
	require.NoError(t, err)
	require.Equal(t, int64(p1.SerializeSize()), w1)

	w2, err := full1.WriteTo(&buf)
	require.NoError(t, err)
	require.Equal(t, int64(full1.SerializeSize()), w2)
	require.Equal(t, w1+w2, int64(buf.Len()))

	// Compact format must omit internal hashes -> strictly smaller than 32*NodeCount.
	require.Less(t, full1.SerializeSize(), full1.NodeCount()*32)

	r1, got1, err := RestoreFrom(&buf)
	require.NoError(t, err)
	require.Equal(t, w1, r1)
	require.NoError(t, got1.sanityCheck())
	require.Equal(t, p1.GetRoots(), got1.GetRoots())
	require.Equal(t, p1.GetNumLeaves(), got1.GetNumLeaves())
	require.Equal(t, p1.CachedLeaves(), got1.CachedLeaves())
	require.Equal(t, p1.NodeCount(), got1.NodeCount())

	r2, got2, err := RestoreFrom(&buf)
	require.NoError(t, err)
	require.Equal(t, w2, r2)
	require.Equal(t, 0, buf.Len(), "buffer must be fully consumed")
	require.NoError(t, got2.sanityCheck())
	require.True(t, got2.IsFull())
	require.Equal(t, full1.GetRoots(), got2.GetRoots())
	require.Equal(t, full1.CachedLeaves(), got2.CachedLeaves())

	// Corrupt stream cases must all fail without modifying receiver.
	var validBuf bytes.Buffer
	_, err = p1.WriteTo(&validBuf)
	require.NoError(t, err)
	validBytes := validBuf.Bytes()

	corruptCases := []struct {
		name string
		data []byte
	}{
		{"empty", nil},
		{"truncated header", validBytes[:5]},
		{"bad magic", append([]byte("XXXX"), validBytes[4:]...)},
		{"bad version", func() []byte { b := append([]byte(nil), validBytes...); b[4] = 99; return b }()},
		{"unknown flags", func() []byte { b := append([]byte(nil), validBytes...); b[5] = 0x80; return b }()},
		{"truncated body", validBytes[:len(validBytes)-10]},
		{"depth bomb on row-0 root", func() []byte {
			var b [headerSize + 1]byte
			copy(b[0:4], serializeMagic[:])
			b[4] = serializeVersion
			binary.LittleEndian.PutUint64(b[6:14], 1) // 1 leaf -> maxDepth = 0
			b[14] = tagInternal
			return b[:]
		}()},
		{"prunable pair", func() []byte {
			var b bytes.Buffer
			var hdr [headerSize]byte
			copy(hdr[0:4], serializeMagic[:])
			hdr[4] = serializeVersion
			binary.LittleEndian.PutUint64(hdr[6:14], 2) // 2 leaves -> maxDepth = 1
			b.Write(hdr[:])
			b.WriteByte(tagInternal)
			h1, h2 := testHash(1), testHash(2)
			b.WriteByte(tagDeadEnd)
			b.Write(h1[:])
			b.WriteByte(tagDeadEnd)
			b.Write(h2[:])
			return b.Bytes()
		}()},
	}

	origRoots := got1.GetRoots()
	for _, tc := range corruptCases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := got1.ReadFrom(bytes.NewReader(tc.data))
			require.Error(t, err)
			require.Equal(t, origRoots, got1.GetRoots(), "receiver must remain untouched on error")
		})
	}
}

func TestCloneCopyWithRootsAndString(t *testing.T) {
	t.Parallel()

	p := New()
	leaves := testLeaves(0, 8, func(i uint64) bool { return i == 0 || i == 7 })
	require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))

	// Small tree String() and AllSubTreesToString() should render non-empty trees.
	s := p.String()
	require.NotEmpty(t, s)
	require.NotContains(t, s, "Can't print")
	require.NotEmpty(t, p.AllSubTreesToString())

	cp := p.Clone()
	require.NoError(t, cp.sanityCheck())
	require.Equal(t, p.GetRoots(), cp.GetRoots())
	require.Equal(t, p.CachedLeaves(), cp.CachedLeaves())

	rootsOnly := p.CopyWithRoots()
	require.NoError(t, rootsOnly.sanityCheck())
	require.Equal(t, p.GetRoots(), rootsOnly.GetRoots())
	require.Equal(t, 0, rootsOnly.CachedLeaves())

	// Mutating clone leaves original intact.
	require.NoError(t, cp.Prune([]utreexo.Hash{leaves[0].Hash}))
	require.Equal(t, 1, cp.CachedLeaves())
	require.Equal(t, 2, p.CachedLeaves())

	// NewFromStump / NewFromRoots round-trip and validation.
	fromStump, err := NewFromStump(p.GetStump())
	require.NoError(t, err)
	require.NoError(t, fromStump.sanityCheck())
	require.Equal(t, p.GetRoots(), fromStump.GetRoots())

	_, err = NewFromRoots(nil, 5)
	require.Error(t, err)

	// GetLeafPositions batch lookup and explicit Compact().
	pSized := New(WithExpectedNodes(16))
	bigLeaves := testLeaves(0, 129, func(i uint64) bool { return i%32 == 0 })
	require.NoError(t, pSized.Modify(bigLeaves, nil, utreexo.Proof{}))
	// Tree with >6 rows hits the root-list String() branch (treeRowsView.GetRoots).
	require.Contains(t, pSized.String(), "Can't print")

	query := []utreexo.Hash{bigLeaves[0].Hash, bigLeaves[1].Hash, bigLeaves[64].Hash, {}}
	positions, found := pSized.GetLeafPositions(query)
	require.Equal(t, []bool{true, false, true, false}, found)
	require.Equal(t, uint64(0), positions[0])
	require.Equal(t, uint64(64), positions[2])

	pSized.Compact()
	require.NoError(t, pSized.sanityCheck())
	pos64, ok := pSized.GetLeafPosition(bigLeaves[64].Hash)
	require.True(t, ok)
	require.Equal(t, uint64(64), pos64)
}

func TestConcurrentAccess(t *testing.T) {
	t.Parallel()

	p := New()
	full := New(WithFull(true))

	initLeaves := testLeaves(0, 128, func(i uint64) bool { return i%2 == 0 })
	require.NoError(t, p.Modify(initLeaves, nil, utreexo.Proof{}))
	require.NoError(t, full.Modify(initLeaves, nil, utreexo.Proof{}))

	var wg sync.WaitGroup
	stop := make(chan struct{})

	// Concurrent readers.
	for r := 0; r < 4; r++ {
		wg.Add(1)
		go func(seed int64) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(seed))
			for {
				select {
				case <-stop:
					return
				default:
				}
				_ = p.GetRoots()
				_ = p.GetStump()
				_ = p.GetNumLeaves()
				_ = p.GetTreeRows()
				_ = p.CachedLeaves()
				_ = p.NodeCount()
				idx := rng.Intn(len(initLeaves))
				h := initLeaves[idx].Hash
				if pos, ok := p.GetLeafPosition(h); ok {
					_ = p.GetHash(pos)
					_, _ = p.Prove([]utreexo.Hash{h})
				}
			}
		}(int64(r + 1))
	}

	// Sequential writer performing Modify, Verify, Prune, and Undo.
	nextSeed := uint64(1000)
	for step := 0; step < 30; step++ {
		prevRoots := p.GetRoots()
		adds := testLeaves(nextSeed, 5, func(i uint64) bool { return i%2 == 0 })
		nextSeed += 5
		addHashes := make([]utreexo.Hash, len(adds))
		for i, a := range adds {
			addHashes[i] = a.Hash
		}

		var dels []utreexo.Hash
		var pr utreexo.Proof
		if step < len(initLeaves)/2 {
			dels = []utreexo.Hash{initLeaves[step*2+1].Hash}
			var err error
			pr, err = full.Prove(dels)
			require.NoError(t, err)
			require.NoError(t, p.Verify(dels, pr, false))
		}

		require.NoError(t, p.Modify(adds, dels, pr))
		require.NoError(t, full.Modify(adds, dels, pr))

		if step%5 == 4 {
			require.NoError(t, p.Undo(addHashes, pr, dels, prevRoots))
			require.NoError(t, full.Undo(addHashes, pr, dels, prevRoots))
			require.NoError(t, p.Modify(adds, dels, pr))
			require.NoError(t, full.Modify(adds, dels, pr))
		}
	}

	close(stop)
	wg.Wait()
	require.NoError(t, p.sanityCheck())
	require.Equal(t, full.GetRoots(), p.GetRoots())
}
