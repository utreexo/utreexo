package forest

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math/bits"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

// checkSubtree256 verifies that every live leaf in s is non-empty and that
// every internal presence mask (m1..m8) and live node hash matches a fresh
// bottom-up rebuild from m0.
func checkSubtree256(name string, s *subtree256) error {
	var rebuilt subtree256
	for idx := 0; idx < tileLeaves; idx++ {
		if !s.m0.has(uint8(idx)) {
			continue
		}
		h := s.nodes[256+idx]
		if h == emptyHash {
			return fmt.Errorf("%s: live bit set for empty leaf at localIdx %d", name, idx)
		}
		rebuilt.setLeaf(uint8(idx), h)
	}
	rebuilt.rebuildAll()

	if s.m1 != rebuilt.m1 || s.m2 != rebuilt.m2 || s.m3 != rebuilt.m3 ||
		s.m4 != rebuilt.m4 || s.m5 != rebuilt.m5 || s.m6 != rebuilt.m6 ||
		s.m7 != rebuilt.m7 || s.m8 != rebuilt.m8 {
		return fmt.Errorf("%s: internal presence mask mismatch", name)
	}
	for r := uint8(1); r <= tileRows; r++ {
		count := uint16(tileLeaves >> r)
		for idx := uint16(0); idx < count; idx++ {
			if rebuilt.isLive(r, idx) {
				got := s.nodeHash(r, idx)
				want := rebuilt.nodeHash(r, idx)
				if got != want {
					return fmt.Errorf("%s: invalid internal hash at row %d idx %d: got %x, want %x",
						name, r, idx, got[:8], want[:8])
				}
			}
		}
	}
	return nil
}

// sanityCheck verifies internal structural, hash, and index invariants across
// all three tiers, posIndex, blockPrefix, and GetRoots/GetLeafPosition/GetHash.
func (f *Forest) sanityCheck() error {
	type liveLeafCheck struct {
		leafPos uint64
		hash    utreexo.Hash
	}

	var liveLeaves []liveLeafCheck
	var roots []utreexo.Hash
	var numLeaves uint64

	err := func() error {
		f.mu.RLock()
		defer f.mu.RUnlock()

		numLeaves = f.numLeaves

		// 1. blockPrefix consistency.
		if uint64(len(f.blockPrefix)) != f.numBlocks+1 {
			return fmt.Errorf("blockPrefix len %d != numBlocks+1 (%d)", len(f.blockPrefix), f.numBlocks+1)
		}
		if f.blockPrefix[0] != 0 {
			return fmt.Errorf("blockPrefix[0] = %d, want 0", f.blockPrefix[0])
		}
		if f.blockPrefix[f.numBlocks] != f.numLeaves {
			return fmt.Errorf("blockPrefix[%d] = %d, want numLeaves %d",
				f.numBlocks, f.blockPrefix[f.numBlocks], f.numLeaves)
		}
		for i := 1; i < len(f.blockPrefix); i++ {
			if f.blockPrefix[i] < f.blockPrefix[i-1] {
				return fmt.Errorf("blockPrefix not monotonic at %d: %d < %d",
					i, f.blockPrefix[i], f.blockPrefix[i-1])
			}
		}

		// 2. Tail tile bounds & internal hash consistency.
		tailCount := uint16(f.numLeaves & (tileLeaves - 1))
		for idx := tailCount; idx < tileLeaves; idx++ {
			if f.tailTile.m0.has(uint8(idx)) {
				return fmt.Errorf("tailTile has live leaf at %d >= tailCount %d", idx, tailCount)
			}
		}
		if err := checkSubtree256("tailTile", &f.tailTile); err != nil {
			return err
		}

		numFullTiles := f.numLeaves >> tileRows
		liveLeaves = make([]liveLeafCheck, 0, f.posIdx.LiveCount())

		// 3. Full tiles: compact consistency, row-8 root parity with midTree, and live leaf collection.
		var tileBuf subtree256
		for tid := uint64(0); tid < numFullTiles; tid++ {
			ct, ok, err := f.tiles.get(tid, &f.mid)
			if err != nil {
				return fmt.Errorf("load full tile %d: %w", tid, err)
			}
			var wantRoot utreexo.Hash
			if ok && !ct.mask.isEmpty() {
				if ct.mask.count() != len(ct.hashes) {
					return fmt.Errorf("tile %d compact count mismatch: mask=%d hashes=%d",
						tid, ct.mask.count(), len(ct.hashes))
				}
				for i, h := range ct.hashes {
					if h == emptyHash {
						return fmt.Errorf("tile %d contains empty hash at compact idx %d", tid, i)
					}
				}
				tileBuf.loadCompact(ct.mask, ct.hashes)
				wantRoot = tileBuf.root()

				basePos := tid << tileRows
				pos := 0
				for w := 0; w < 4; w++ {
					word := ct.mask[w]
					for word != 0 {
						b := bits.TrailingZeros64(word)
						liveLeaves = append(liveLeaves, liveLeafCheck{
							leafPos: basePos + uint64(w*64+b),
							hash:    ct.hashes[pos],
						})
						pos++
						word &= word - 1
					}
				}
			}
			gotRoot, err := f.mid.tileRoot(tid)
			if err != nil {
				return fmt.Errorf("mid.tileRoot(%d): %w", tid, err)
			}
			if gotRoot != wantRoot {
				return fmt.Errorf("invalid parent: tile %d root mismatch: mid=%x, tile=%x",
					tid, gotRoot[:8], wantRoot[:8])
			}
		}

		// Collect live leaves from tailTile.
		tailBase := numFullTiles << tileRows
		for idx := uint16(0); idx < tailCount; idx++ {
			if f.tailTile.m0.has(uint8(idx)) {
				liveLeaves = append(liveLeaves, liveLeafCheck{
					leafPos: tailBase + uint64(idx),
					hash:    f.tailTile.leafHash(uint8(idx)),
				})
			}
		}

		// 4. posIndex shard counts, slot invariants, and bijection with live leaves.
		var totalShardLive uint64
		for si := range f.posIdx.shards {
			sh := &f.posIdx.shards[si]
			var occupied uint64
			var liveInShard uint64
			var overflowSlotSum uint64
			for _, sl := range sh.slots {
				if sl.tag == 0 {
					continue
				}
				occupied++
				if sl.val&overflowFlagBit != 0 {
					n := sl.val &^ overflowFlagBit
					if n == 0 {
						return fmt.Errorf("posIdx shard %d has empty overflow slot", si)
					}
					liveInShard += n
					overflowSlotSum += n
					continue
				}
				liveInShard++
				lp := unpackLeafPos(sl.val)
				if lp >= f.numLeaves {
					return fmt.Errorf("posIdx shard %d points out of range: leafPos=%d >= numLeaves=%d",
						si, lp, f.numLeaves)
				}
				h, err := f.readLeafHashLocked(lp)
				if err != nil {
					return fmt.Errorf("posIdx shard %d read leaf %d: %w", si, lp, err)
				}
				if h == emptyHash {
					return fmt.Errorf("posIdx shard %d points to deleted/empty leaf at pos %d", si, lp)
				}
				if int(h[0]) != si || hashTag(h) != sl.tag {
					return fmt.Errorf("posIdx shard %d slot tag mismatch for leaf at pos %d", si, lp)
				}
			}
			if occupied != sh.count {
				return fmt.Errorf("posIdx shard %d count mismatch: stored=%d actual=%d",
					si, sh.count, occupied)
			}
			if overflowSlotSum != uint64(len(sh.overflow)) {
				return fmt.Errorf("posIdx shard %d overflow count mismatch: slots=%d map=%d",
					si, overflowSlotSum, len(sh.overflow))
			}
			if liveInShard != sh.liveEntries {
				return fmt.Errorf("posIdx shard %d liveEntries mismatch: stored=%d actual=%d",
					si, sh.liveEntries, liveInShard)
			}
			for h, packed := range sh.overflow {
				lp := unpackLeafPos(packed)
				gotH, err := f.readLeafHashLocked(lp)
				if err != nil {
					return fmt.Errorf("posIdx overflow read leaf %d: %w", lp, err)
				}
				if gotH != h {
					return fmt.Errorf("posIdx overflow hash mismatch at pos %d", lp)
				}
			}
			totalShardLive += liveInShard
		}

		if totalShardLive != uint64(len(liveLeaves)) {
			return fmt.Errorf("posIdx live count mismatch: posIdx=%d, liveLeaves=%d",
				totalShardLive, len(liveLeaves))
		}

		for _, ll := range liveLeaves {
			packed, ok, err := f.posIdx.GetVerified(ll.hash, f.readLeafHashLocked)
			if err != nil {
				return fmt.Errorf("posIdx.GetVerified leaf %d: %w", ll.leafPos, err)
			}
			if !ok {
				return fmt.Errorf("live leaf at pos %d missing from posIdx", ll.leafPos)
			}
			if unpackLeafPos(packed) != ll.leafPos {
				return fmt.Errorf("posIdx leafPos mismatch: got %d, want %d", unpackLeafPos(packed), ll.leafPos)
			}
			wantAddIdx, err := deriveAddIndex(f.blockPrefix, ll.leafPos)
			if err != nil {
				return fmt.Errorf("deriveAddIndex(%d): %w", ll.leafPos, err)
			}
			if unpackAddIndex(packed) != wantAddIdx {
				return fmt.Errorf("posIdx addIndex mismatch at pos %d: got %d, want %d",
					ll.leafPos, unpackAddIndex(packed), wantAddIdx)
			}
		}

		// 5. Tier 1 (midTree) consistency.
		numChunksAllocLimit := (numFullTiles + tileLeaves - 1) >> tileRows
		for cid, ch := range f.mid.dirty {
			if cid >= numChunksAllocLimit {
				if ch != nil {
					return fmt.Errorf("midTree dirty has non-nil stale chunk %d >= limit %d", cid, numChunksAllocLimit)
				}
				continue
			}
			if ch == nil {
				continue
			}
			if ch.isEmpty() {
				return fmt.Errorf("midTree dirty chunk %d is empty but not nil", cid)
			}
			if cid == (numFullTiles >> tileRows) {
				remTiles := uint16(numFullTiles & (tileLeaves - 1))
				for idx := remTiles; idx < tileLeaves; idx++ {
					if ch.m0.has(uint8(idx)) {
						return fmt.Errorf("midTree tail chunk %d has live tile bit at %d >= %d", cid, idx, remTiles)
					}
				}
			}
			if err := checkSubtree256(fmt.Sprintf("midChunk[%d]", cid), ch); err != nil {
				return err
			}
		}
		if f.mid.hasTailChunk && f.mid.tailChunk != nil {
			cid := f.mid.tailChunkID
			if cid >= numChunksAllocLimit {
				return fmt.Errorf("midTree pinned tail chunk %d >= limit %d", cid, numChunksAllocLimit)
			}
			if err := checkSubtree256(fmt.Sprintf("midTailChunk[%d]", cid), f.mid.tailChunk); err != nil {
				return err
			}
		}
		if f.mid.dbpath != "" {
			f.mid.cacheMu.Lock()
			if f.mid.maxCleanChunks > 0 && len(f.mid.cleanMap) > f.mid.maxCleanChunks {
				n := len(f.mid.cleanMap)
				f.mid.cacheMu.Unlock()
				return fmt.Errorf("midTree cleanMap len %d exceeds maxCleanChunks %d", n, f.mid.maxCleanChunks)
			}
			if len(f.mid.cleanMap) != f.mid.lruList.Len() {
				nMap, nList := len(f.mid.cleanMap), f.mid.lruList.Len()
				f.mid.cacheMu.Unlock()
				return fmt.Errorf("midTree cleanMap len %d != lruList len %d", nMap, nList)
			}
			for cid, el := range f.mid.cleanMap {
				if _, isDirty := f.mid.dirty[cid]; isDirty {
					f.mid.cacheMu.Unlock()
					return fmt.Errorf("midTree chunk %d in both dirty and cleanMap", cid)
				}
				if _, isInline := f.mid.inlineTile[cid]; isInline {
					f.mid.cacheMu.Unlock()
					return fmt.Errorf("midTree chunk %d in both cleanMap and inlineTile", cid)
				}
				ch := el.Value.(*cachedMidChunk).ch
				if err := checkSubtree256(fmt.Sprintf("midCleanChunk[%d]", cid), ch); err != nil {
					f.mid.cacheMu.Unlock()
					return err
				}
			}
			for cid := range f.mid.inlineTile {
				if _, isDirty := f.mid.dirty[cid]; isDirty {
					f.mid.cacheMu.Unlock()
					return fmt.Errorf("midTree chunk %d in both dirty and inlineTile", cid)
				}
				if cid >= (f.numLeaves >> chunkRows) {
					f.mid.cacheMu.Unlock()
					return fmt.Errorf("midTree inlineTile chunk %d >= numFullChunks %d", cid, f.numLeaves>>chunkRows)
				}
			}
			f.mid.cacheMu.Unlock()
		}

		// 6. Tier 2 (topTree) consistency.
		wantFullChunks := f.numLeaves >> chunkRows
		if f.top.numChunks != wantFullChunks {
			return fmt.Errorf("topTree.numChunks = %d, want %d", f.top.numChunks, wantFullChunks)
		}
		for cid := uint64(0); cid < f.top.numChunks; cid++ {
			var wantRoot utreexo.Hash
			ch, err := f.mid.getChunk(cid)
			if err != nil {
				return fmt.Errorf("mid.getChunk(%d): %w", cid, err)
			}
			if ch != nil {
				wantRoot = ch.root()
			}
			gotLive := f.top.isLive(0, cid)
			wantLive := wantRoot != emptyHash
			if gotLive != wantLive {
				return fmt.Errorf("topTree level 0 chunk %d live=%v, want %v", cid, gotLive, wantLive)
			}
			if wantLive && f.top.levels[0][cid] != wantRoot {
				return fmt.Errorf("invalid parent: topTree level 0 chunk %d hash mismatch", cid)
			}
		}
		for l := uint8(1); l < 48; l++ {
			n := f.top.numChunks >> l
			if n == 0 {
				break
			}
			for i := uint64(0); i < n; i++ {
				var lh, rh utreexo.Hash
				if f.top.isLive(l-1, i<<1) {
					lh = f.top.levels[l-1][i<<1]
				}
				if f.top.isLive(l-1, (i<<1)|1) {
					rh = f.top.levels[l-1][(i<<1)|1]
				}
				want := utreexo.ParentHash(lh, rh)
				wantLive := want != emptyHash
				gotLive := f.top.isLive(l, i)
				if gotLive != wantLive {
					return fmt.Errorf("topTree level %d idx %d live=%v, want %v", l, i, gotLive, wantLive)
				}
				if wantLive && f.top.levels[l][i] != want {
					return fmt.Errorf("invalid parent: topTree level %d idx %d hash mismatch", l, i)
				}
			}
		}

		roots = f.getRootsLocked()
		if len(roots) != bits.OnesCount64(f.numLeaves) {
			return fmt.Errorf("root count %d != popcount(%d)=%d",
				len(roots), f.numLeaves, bits.OnesCount64(f.numLeaves))
		}
		return nil
	}()
	if err != nil {
		return err
	}

	// 7. Public read-API checks (outside RLock).
	rootPositions := utreexo.RootPositions(numLeaves, DefaultForestRows)
	if len(rootPositions) != len(roots) {
		return fmt.Errorf("RootPositions len %d != roots len %d", len(rootPositions), len(roots))
	}
	for i, rPos := range rootPositions {
		if got := f.GetHash(rPos); got != roots[i] {
			return fmt.Errorf("GetHash(rootPos[%d]=%d) = %x, want %x",
				i, rPos, got[:8], roots[i][:8])
		}
	}
	for _, ll := range liveLeaves {
		pos, ok := f.GetLeafPosition(ll.hash)
		if !ok {
			return fmt.Errorf("GetLeafPosition failed for live leaf at leafPos %d", ll.leafPos)
		}
		if got := f.GetHash(pos); got != ll.hash {
			return fmt.Errorf("GetHash(%d) = %x, want live leaf %x", pos, got[:8], ll.hash[:8])
		}
	}

	return nil
}

// --- Shared helpers mirrored from root package pollard_test.go / mappollard_test.go / forest_test.go ---

// compatSimChain mirrors simChain from utreexo/pollard_test.go identically.
type compatSimChain struct {
	ttlSlices    [][]utreexo.Hash
	blockHeight  int32
	leafCounter  uint64
	durationMask uint32
	lookahead    int32
	rnd          *rand.Rand
}

func newCompatSimChainWithSeed(duration uint32, seed int64) *compatSimChain {
	var s compatSimChain
	s.blockHeight = -1
	s.durationMask = duration
	s.ttlSlices = make([][]utreexo.Hash, s.durationMask+1)
	s.rnd = rand.New(rand.NewSource(seed))
	s.lookahead = 7
	return &s
}

func (s *compatSimChain) NextBlock(numAdds uint32) ([]utreexo.Leaf, []int32, []utreexo.Hash) {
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

// compatGetAddsAndDels mirrors getAddsAndDels from utreexo/pollard_test.go using
// a deterministic RNG so fuzz runs are reproducible.
func compatGetAddsAndDels(rng *rand.Rand, currentLeaves, addCount, delCount uint32) ([]utreexo.Leaf, []utreexo.Hash, []uint64) {
	if addCount == 0 {
		return nil, nil, nil
	}
	leaves := make([]utreexo.Leaf, addCount)
	for i := uint32(0); i < addCount; i++ {
		var h utreexo.Hash
		binary.LittleEndian.PutUint32(h[:4], i+currentLeaves)
		h[31] = 0xFF
		leaves[i] = utreexo.Leaf{Hash: h}
	}

	if delCount == 0 {
		return leaves, nil, nil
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

func compatProofSanity(proof utreexo.Proof) error {
	targetMap := make(map[uint64]int, len(proof.Targets))
	for idx, target := range proof.Targets {
		if foundIdx, found := targetMap[target]; found {
			return fmt.Errorf("proofSanity fail: duplicate target at idx %d and %d in targets: %v",
				foundIdx, idx, proof.Targets)
		}
		targetMap[target] = idx
	}
	return nil
}

func compatAssertEqualProof(t *testing.T, want, got utreexo.Proof, context string) {
	t.Helper()
	if len(want.Targets) == 0 {
		require.Empty(t, got.Targets, "%s: expected empty targets", context)
	} else {
		require.Equal(t, want.Targets, got.Targets, "%s: targets mismatch", context)
	}
	if len(want.Proof) == 0 {
		require.Empty(t, got.Proof, "%s: expected empty proof hashes", context)
	} else {
		require.Equal(t, want.Proof, got.Proof, "%s: proof hashes mismatch", context)
	}
}

func compatApplySingleModify(acc utreexo.Utreexo, adds []utreexo.Leaf, dels []utreexo.Hash) error {
	if acc.GetNumLeaves() == 0 {
		if err := acc.Modify(adds, nil, utreexo.Proof{}); err != nil {
			return err
		}
		proof, err := acc.Prove(dels)
		if err != nil {
			return err
		}
		return acc.Modify(nil, dels, proof)
	}
	proof, err := acc.Prove(dels)
	if err != nil {
		return err
	}
	return acc.Modify(adds, dels, proof)
}

func compatTestHashFromInt(n int) utreexo.Hash {
	var buf [8]byte
	binary.BigEndian.PutUint64(buf[:], uint64(n))
	return sha256.Sum256(buf[:])
}

// --- Ported unit tests from utreexo/forest_test.go, pollard_test.go, mappollard_test.go ---

// TestCompatForestSanityCheck mirrors TestForestSanityCheck from utreexo/forest_test.go.
func TestCompatForestSanityCheck(t *testing.T) {
	setupForest := func(t *testing.T) (*Forest, []utreexo.Hash) {
		t.Helper()
		f, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		t.Cleanup(f.pool.close)

		hashes := make([]utreexo.Hash, 4)
		leaves := make([]utreexo.Leaf, 4)
		for i := range 4 {
			hashes[i] = compatTestHashFromInt(i + 1)
			leaves[i] = utreexo.Leaf{Hash: hashes[i]}
		}
		require.NoError(t, f.Modify(leaves, nil, utreexo.Proof{}))
		return f, hashes
	}

	tests := []struct {
		name    string
		corrupt func(t *testing.T, f *Forest, hashes []utreexo.Hash)
		wantErr bool
		errStr  string
	}{
		{
			name:    "valid forest passes",
			corrupt: func(t *testing.T, f *Forest, hashes []utreexo.Hash) {},
			wantErr: false,
		},
		{
			name: "extra posIndex entry detected",
			corrupt: func(t *testing.T, f *Forest, hashes []utreexo.Hash) {
				wrongHash := compatTestHashFromInt(999)
				require.NoError(t, f.posIdx.Insert(wrongHash, packPosAddIndex(0, 0), f.readLeafHashLocked))
			},
			wantErr: true,
		},
		{
			name: "corrupted leaf hash detected",
			corrupt: func(t *testing.T, f *Forest, hashes []utreexo.Hash) {
				f.tailTile.nodes[256] = compatTestHashFromInt(999)
			},
			wantErr: true,
		},
		{
			name: "corrupted internal root detected",
			corrupt: func(t *testing.T, f *Forest, hashes []utreexo.Hash) {
				// Row 2 idx 0 is the root of a 4-leaf subtree: nodes[(1<<(8-2))+0] = nodes[64].
				f.tailTile.nodes[64] = compatTestHashFromInt(999)
			},
			wantErr: true,
			errStr:  "invalid internal hash",
		},
		{
			name: "corrupted full tile root in midTree detected",
			corrupt: func(t *testing.T, f *Forest, hashes []utreexo.Hash) {
				// Push past 256 leaves so tile 0 lives in midTree.
				require.NoError(t, f.Modify(makeSeqLeaves(10, 256), nil, utreexo.Proof{}))
				ch, err := f.mid.getChunk(0)
				require.NoError(t, err)
				require.NotNil(t, ch)
				ch.setLeaf(0, compatTestHashFromInt(999))
				ch.rebuildAll()
			},
			wantErr: true,
			errStr:  "invalid parent",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			f, hashes := setupForest(t)
			tc.corrupt(t, f, hashes)

			err := f.sanityCheck()
			if tc.wantErr {
				require.Error(t, err, "sanityCheck should have failed")
				if tc.errStr != "" {
					require.Contains(t, err.Error(), tc.errStr)
				}
			} else {
				require.NoError(t, err, "sanityCheck failed on valid forest")
			}
		})
	}
}

// TestCompatUndo runs all 12 targeted undo vectors from TestUndo in utreexo/pollard_test.go
// against forest.Forest (both in-memory and disk-backed with Flush before Undo) and
// cross-checks every step against utreexo.Pollard + sanityCheck().
func TestCompatUndo(t *testing.T) {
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

	for _, onDisk := range []bool{false, true} {
		mode := "memory"
		if onDisk {
			mode = "disk"
		}
		t.Run(mode, func(t *testing.T) {
			for i, tc := range tests {
				var f *Forest
				var err error
				if onDisk {
					f, err = Open(t.TempDir(), WithWorkers(1))
				} else {
					f, err = NewMemory(WithWorkers(1))
				}
				require.NoError(t, err)

				p := utreexo.NewAccumulator()

				adds := make([]utreexo.Leaf, len(tc.startAdds))
				for j, h := range tc.startAdds {
					adds[j] = utreexo.Leaf{Hash: h, Remember: true}
				}

				require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}), "case %d start adds", i)
				require.NoError(t, p.Modify(adds, nil, utreexo.Proof{}), "case %d pollard start adds", i)

				startProof, err := f.Prove(tc.startDels)
				require.NoError(t, err, "case %d start prove", i)
				pStartProof, err := p.Prove(tc.startDels)
				require.NoError(t, err, "case %d pollard start prove", i)
				compatAssertEqualProof(t, pStartProof, startProof, fmt.Sprintf("case %d start proof", i))

				require.NoError(t, f.Modify(nil, tc.startDels, startProof), "case %d start dels", i)
				require.NoError(t, p.Modify(nil, tc.startDels, pStartProof), "case %d pollard start dels", i)

				beforeRoots := f.GetRoots()
				require.Equal(t, p.GetRoots(), beforeRoots, "case %d before roots vs pollard", i)

				modifyAdds := make([]utreexo.Leaf, len(tc.modifyAdds))
				for j, h := range tc.modifyAdds {
					modifyAdds[j] = utreexo.Leaf{Hash: h}
				}

				modifyProof, err := f.Prove(tc.modifyDels)
				require.NoError(t, err, "case %d modify prove", i)
				require.NoError(t, compatProofSanity(modifyProof), "case %d proofSanity", i)

				pModifyProof, err := p.Prove(tc.modifyDels)
				require.NoError(t, err, "case %d pollard modify prove", i)
				compatAssertEqualProof(t, pModifyProof, modifyProof, fmt.Sprintf("case %d modify proof", i))

				require.NoError(t, f.Modify(modifyAdds, tc.modifyDels, modifyProof), "case %d modify", i)
				require.NoError(t, p.Modify(modifyAdds, tc.modifyDels, pModifyProof), "case %d pollard modify", i)
				require.Equal(t, p.GetRoots(), f.GetRoots(), "case %d after modify roots", i)
				require.NoError(t, f.sanityCheck(), "case %d sanityCheck after modify", i)

				if onDisk {
					require.NoError(t, f.Flush(makeBestHash(uint64(i+1))))
				}

				require.NoError(t, f.Undo(tc.modifyAdds, modifyProof, tc.modifyDels, beforeRoots), "case %d undo", i)
				require.NoError(t, p.Undo(tc.modifyAdds, pModifyProof, tc.modifyDels, beforeRoots), "case %d pollard undo", i)

				require.Equal(t, beforeRoots, f.GetRoots(), "case %d roots after undo", i)
				require.Equal(t, p.GetRoots(), f.GetRoots(), "case %d roots vs pollard after undo", i)
				require.NoError(t, f.sanityCheck(), "case %d sanityCheck after undo", i)

				if onDisk {
					require.NoError(t, f.Close(makeBestHash(uint64(i+100))))
				} else {
					f.pool.close()
				}
			}
		})
	}
}

// TestCompatModify mirrors TestModify from utreexo/pollard_test.go (zombie/empty root case).
func TestCompatModify(t *testing.T) {
	t.Parallel()

	mods := []struct {
		adds []utreexo.Leaf
		dels []utreexo.Hash
	}{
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
			dels: []utreexo.Hash{},
		},
	}

	f, err := NewMemory(WithWorkers(1))
	require.NoError(t, err)
	defer f.pool.close()

	p := utreexo.NewAccumulator()

	for step, mod := range mods {
		require.NoError(t, compatApplySingleModify(f, mod.adds, mod.dels), "forest step %d", step)
		require.NoError(t, compatApplySingleModify(&p, mod.adds, mod.dels), "pollard step %d", step)
		require.Equal(t, p.GetRoots(), f.GetRoots(), "step %d roots mismatch", step)
		require.NoError(t, f.sanityCheck(), "step %d sanityCheck", step)
	}
}

// TestCompatGetLeafPosition mirrors TestGetLeafPosition from utreexo/pollard_test.go
// and TestMapPollardGetLeafPosition from utreexo/mappollard_test.go.
func TestCompatGetLeafPosition(t *testing.T) {
	t.Parallel()

	t.Run("leaves_and_non_leaves", func(t *testing.T) {
		f, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer f.pool.close()

		leaves := make([]utreexo.Leaf, 10)
		for i := range leaves {
			leaves[i] = utreexo.Leaf{Hash: utreexo.Hash{uint8(i + 1)}}
		}
		require.NoError(t, f.Modify(leaves, nil, utreexo.Proof{}))

		type expectedRes struct {
			pos   uint64
			found bool
		}
		hashes := []utreexo.Hash{
			{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10},
			utreexo.ParentHash(utreexo.Hash{1}, utreexo.Hash{2}),
			utreexo.ParentHash(utreexo.Hash{3}, utreexo.Hash{4}),
			utreexo.ParentHash(utreexo.Hash{5}, utreexo.Hash{6}),
			utreexo.ParentHash(utreexo.Hash{7}, utreexo.Hash{8}),
			utreexo.ParentHash(utreexo.Hash{9}, utreexo.Hash{10}),
			utreexo.ParentHash(
				utreexo.ParentHash(utreexo.Hash{1}, utreexo.Hash{2}),
				utreexo.ParentHash(utreexo.Hash{3}, utreexo.Hash{4}),
			),
			utreexo.ParentHash(
				utreexo.ParentHash(utreexo.Hash{5}, utreexo.Hash{6}),
				utreexo.ParentHash(utreexo.Hash{7}, utreexo.Hash{8}),
			),
			utreexo.ParentHash(
				utreexo.ParentHash(
					utreexo.ParentHash(utreexo.Hash{1}, utreexo.Hash{2}),
					utreexo.ParentHash(utreexo.Hash{3}, utreexo.Hash{4}),
				),
				utreexo.ParentHash(
					utreexo.ParentHash(utreexo.Hash{5}, utreexo.Hash{6}),
					utreexo.ParentHash(utreexo.Hash{7}, utreexo.Hash{8}),
				),
			),
		}
		expected := []expectedRes{
			{0, true}, {1, true}, {2, true}, {3, true}, {4, true},
			{5, true}, {6, true}, {7, true}, {8, true}, {9, true},
			{0, false}, {0, false}, {0, false}, {0, false},
			{0, false}, {0, false}, {0, false}, {0, false},
		}

		for i, h := range hashes {
			gotPos, found := f.GetLeafPosition(h)
			require.Equal(t, expected[i].found, found, "hash %d found mismatch", i)
			require.Equal(t, expected[i].pos, gotPos, "hash %d pos mismatch", i)
		}
	})

	t.Run("moved_up_leaf_row63", func(t *testing.T) {
		leaves := make([]utreexo.Leaf, 31)
		for i := range leaves {
			leaves[i] = utreexo.Leaf{Hash: sha256.Sum256([]byte{uint8(i)})}
		}

		f, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer f.pool.close()
		require.NoError(t, f.Modify(leaves, nil, utreexo.Proof{}))

		delHashes := []utreexo.Hash{leaves[1].Hash}
		proof, err := f.Prove(delHashes)
		require.NoError(t, err)
		require.NoError(t, f.Modify(nil, delHashes, proof))

		// Leaf 0 moved up to its parent in row-63 space (matching MapPollard's Parent(0, TreeRows) translated to row 63).
		expected := utreexo.Parent(0, DefaultForestRows)
		got, found := f.GetLeafPosition(leaves[0].Hash)
		require.True(t, found)
		require.Equal(t, expected, got)
		require.Equal(t, leaves[0].Hash, f.GetHash(got))
	})
}

// TestCompatVerifyDeletedLeaf mirrors TestForestVerifyDeletedLeaf from utreexo/forest_test.go,
// adapted for forest.Forest.Verify's full cryptographic proof verification.
func TestCompatVerifyDeletedLeaf(t *testing.T) {
	t.Parallel()

	f, err := NewMemory(WithWorkers(1))
	require.NoError(t, err)
	defer f.pool.close()

	hashes := make([]utreexo.Hash, 4)
	leaves := make([]utreexo.Leaf, 4)
	for i := range 4 {
		hashes[i] = compatTestHashFromInt(i)
		leaves[i] = utreexo.Leaf{Hash: hashes[i]}
	}
	require.NoError(t, f.Modify(leaves, nil, utreexo.Proof{}))

	// Capture valid pre-deletion proof for each leaf (addIndex 0, 1, 2, 3) and verify.
	preProofs := make([]utreexo.Proof, 4)
	for i, h := range hashes {
		pr, err := f.Prove([]utreexo.Hash{h})
		require.NoError(t, err)
		require.NoError(t, f.Verify([]utreexo.Hash{h}, pr, false))
		preProofs[i] = pr
	}

	// Delete leaf at index 2 (addIndex=2).
	delHash := hashes[2]
	require.NoError(t, f.Modify(nil, []utreexo.Hash{delHash}, utreexo.Proof{}))

	// Deleted leaf must now fail Verify (with its old proof), Prove, and GetLeafPosition.
	require.Error(t, f.Verify([]utreexo.Hash{delHash}, preProofs[2], false))
	_, err = f.Prove([]utreexo.Hash{delHash})
	require.Error(t, err)
	_, found := f.GetLeafPosition(delHash)
	require.False(t, found)

	// Surviving leaves (including addIndex > 0) must still prove and verify cleanly.
	for i, h := range hashes {
		if i == 2 {
			continue
		}
		pr, err := f.Prove([]utreexo.Hash{h})
		require.NoError(t, err, "surviving leaf %d Prove", i)
		require.NoError(t, f.Verify([]utreexo.Hash{h}, pr, false), "surviving leaf %d Verify", i)
	}
	require.NoError(t, f.sanityCheck())
}

// TestCompatOpenForest mirrors TestOpenForest from utreexo/forest_test.go.
func TestCompatOpenForest(t *testing.T) {
	t.Parallel()

	tests := []struct {
		name        string
		adds        []utreexo.Leaf
		delHashes   []utreexo.Hash
		flushBefore bool
	}{
		{
			name: "add only",
			adds: []utreexo.Leaf{
				{Hash: utreexo.Hash{1}},
				{Hash: utreexo.Hash{2}},
				{Hash: utreexo.Hash{3}},
				{Hash: utreexo.Hash{4}},
			},
		},
		{
			name: "add then delete",
			adds: []utreexo.Leaf{
				{Hash: utreexo.Hash{1}},
				{Hash: utreexo.Hash{2}},
				{Hash: utreexo.Hash{3}},
				{Hash: utreexo.Hash{4}},
			},
			delHashes: []utreexo.Hash{{2}},
		},
		{
			name: "flush then close",
			adds: []utreexo.Leaf{
				{Hash: utreexo.Hash{1}},
				{Hash: utreexo.Hash{2}},
				{Hash: utreexo.Hash{3}},
			},
			delHashes:   []utreexo.Hash{{2}},
			flushBefore: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			dbpath := t.TempDir()

			f, err := Open(dbpath, WithWorkers(1))
			require.NoError(t, err)
			require.NoError(t, f.Modify(tt.adds, nil, utreexo.Proof{}))
			if len(tt.delHashes) > 0 {
				require.NoError(t, f.Modify(nil, tt.delHashes, utreexo.Proof{}))
			}

			roots := f.GetRoots()
			var bestHash [32]byte
			bestHash[0] = 0xAB
			if tt.flushBefore {
				require.NoError(t, f.Flush(bestHash))
			}
			require.NoError(t, f.Close(bestHash))

			f2, err := Open(dbpath, WithWorkers(1))
			require.NoError(t, err)
			defer func() { _ = f2.Close(bestHash) }()

			require.Equal(t, roots, f2.GetRoots(), "roots should match after reopen")
			require.NoError(t, f2.sanityCheck())
		})
	}
}

// TestCompatUndoAfterRebuild mirrors TestForestUndoAfterRebuild from utreexo/forest_test.go:
// runs 100 simChain blocks, flushes, removes posindex.dat to force full position-index
// rebuild on reopen, and verifies Undo restores exact checkpoint roots + sanityCheck().
func TestCompatUndoAfterRebuild(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	f, err := Open(dir, WithWorkers(2))
	require.NoError(t, err)

	pollard := utreexo.NewAccumulator()
	sc := newCompatSimChainWithSeed(0x42, 0x42)

	for b := range 100 {
		adds, _, delHashes := sc.NextBlock(5)
		proof, err := pollard.Prove(delHashes)
		require.NoError(t, err)

		require.NoError(t, f.Modify(adds, delHashes, utreexo.Proof{}))
		require.NoError(t, pollard.Modify(adds, delHashes, proof))
		require.Equal(t, pollard.GetRoots(), f.GetRoots(), "setup block %d", b)
	}

	checkpointRoots := f.GetRoots()

	adds, _, delHashes := sc.NextBlock(5)
	proof, err := pollard.Prove(delHashes)
	require.NoError(t, err)
	require.NoError(t, f.Modify(adds, delHashes, utreexo.Proof{}))
	require.NoError(t, pollard.Modify(adds, delHashes, proof))

	postModifyRoots := f.GetRoots()
	require.Equal(t, pollard.GetRoots(), postModifyRoots)

	prevAdds := make([]utreexo.Hash, len(adds))
	for i, leaf := range adds {
		prevAdds[i] = leaf.Hash
	}

	bestHash := makeBestHash(101)
	require.NoError(t, f.Close(bestHash))

	// Delete posindex.dat so Open must rebuild posIndex from tile segments + tail tile.
	require.NoError(t, os.Remove(filepath.Join(dir, posIndexFileName)))

	f2, err := Open(dir, WithWorkers(2))
	require.NoError(t, err)
	defer func() { _ = f2.Close(bestHash) }()

	require.Equal(t, postModifyRoots, f2.GetRoots(), "roots after rebuild")
	require.NoError(t, f2.sanityCheck())

	require.NoError(t, f2.Undo(prevAdds, utreexo.Proof{}, delHashes, checkpointRoots))
	require.Equal(t, checkpointRoots, f2.GetRoots(), "roots after Undo on rebuilt forest")
	require.NoError(t, f2.sanityCheck())
}

// --- Ported fuzz tests from utreexo/pollard_test.go, forest_test.go, mappollard_test.go ---

// FuzzCompatModify mirrors FuzzModify from utreexo/pollard_test.go.
func FuzzCompatModify(f *testing.F) {
	f.Add(uint32(8), uint32(2), uint32(3))
	f.Add(uint32(6), uint32(2), uint32(5))
	f.Add(uint32(256), uint32(10), uint32(100))
	f.Add(uint32(1), uint32(0), uint32(1))

	f.Fuzz(func(t *testing.T, startLeaves, modifyAdds, delCount uint32) {
		if delCount > startLeaves || startLeaves > 2048 || modifyAdds > 2048 {
			return
		}

		rng := rand.New(rand.NewSource(int64(startLeaves)<<32 | int64(modifyAdds)<<16 | int64(delCount)))

		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()
		p := utreexo.NewAccumulator()

		leaves, delHashes, delTargets := compatGetAddsAndDels(rng, 0, startLeaves, delCount)
		require.NoError(t, fr.Modify(leaves, nil, utreexo.Proof{}))
		require.NoError(t, p.Modify(leaves, nil, utreexo.Proof{}))

		modifyLeaves, _, _ := compatGetAddsAndDels(rng, uint32(fr.GetNumLeaves()), modifyAdds, 0)
		fProof, err := fr.Prove(delHashes)
		require.NoError(t, err)
		pProof, err := p.Prove(delHashes)
		require.NoError(t, err)

		if len(delTargets) == 0 {
			require.Empty(t, fProof.Targets)
		} else {
			require.Equal(t, delTargets, fProof.Targets)
		}
		compatAssertEqualProof(t, pProof, fProof, "FuzzCompatModify proof")
		require.NoError(t, fr.Verify(delHashes, fProof, false))

		require.NoError(t, fr.Modify(modifyLeaves, delHashes, fProof))
		require.NoError(t, p.Modify(modifyLeaves, delHashes, pProof))
		require.Equal(t, p.GetRoots(), fr.GetRoots())
		require.NoError(t, fr.sanityCheck())
	})
}

// FuzzCompatUndo mirrors FuzzUndo from utreexo/pollard_test.go.
func FuzzCompatUndo(f *testing.F) {
	f.Add(uint8(8), uint8(2), uint8(3))
	f.Add(uint8(6), uint8(2), uint8(5))
	f.Add(uint8(255), uint8(5), uint8(100))
	f.Add(uint8(1), uint8(0), uint8(1))

	f.Fuzz(func(t *testing.T, startLeaves, modifyAdds, delCount uint8) {
		if delCount > startLeaves {
			return
		}

		rng := rand.New(rand.NewSource(int64(startLeaves)<<16 | int64(modifyAdds)<<8 | int64(delCount)))

		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()

		leaves, dels, _ := compatGetAddsAndDels(rng, 0, uint32(startLeaves), uint32(delCount))
		require.NoError(t, fr.Modify(leaves, nil, utreexo.Proof{}))

		beforeRoots := fr.GetRoots()
		bp, err := fr.Prove(dels)
		require.NoError(t, err)
		require.NoError(t, compatProofSanity(bp))
		if fr.GetNumLeaves() != 1 && len(bp.Targets) != len(dels) {
			t.Fatalf("have %d targets but %d dels", len(bp.Targets), len(dels))
		}

		modifyLeaves, _, _ := compatGetAddsAndDels(rng, uint32(fr.GetNumLeaves()), uint32(modifyAdds), 0)
		require.NoError(t, fr.Modify(modifyLeaves, dels, bp))

		modifyAddHashes := make([]utreexo.Hash, len(modifyLeaves))
		for i, ml := range modifyLeaves {
			modifyAddHashes[i] = ml.Hash
		}
		require.NoError(t, fr.Undo(modifyAddHashes, bp, dels, beforeRoots))
		require.NoError(t, fr.sanityCheck())

		afterRoots := fr.GetRoots()
		if !reflect.DeepEqual(beforeRoots, afterRoots) {
			t.Fatalf("roots mismatch after undo: before=%v after=%v", beforeRoots, afterRoots)
		}
	})
}

// FuzzCompatUndoChain mirrors FuzzUndoChain from utreexo/pollard_test.go.
func FuzzCompatUndoChain(f *testing.F) {
	f.Add(uint32(3), uint32(0x07), int64(0x07))
	f.Add(uint32(20), uint32(0x0f), int64(0x42))

	f.Fuzz(func(t *testing.T, numAdds, duration uint32, seed int64) {
		if numAdds > 256 || duration > 0xFF {
			return
		}
		numBlocks := uint32(100)
		if numAdds > 100 {
			numBlocks = 40
		}

		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()

		full := utreexo.NewAccumulator()

		type undoBlock struct {
			proof     utreexo.Proof
			hashes    []utreexo.Hash
			prevRoots []utreexo.Hash
			adds      []utreexo.Leaf
		}
		var undoData []undoBlock

		sc := newCompatSimChainWithSeed(duration, seed)
		for b := 0; b <= int(numBlocks); b++ {
			adds, _, delHashes := sc.NextBlock(numAdds)

			fullProof, err := full.Prove(delHashes)
			require.NoError(t, err)
			require.NoError(t, full.Modify(adds, delHashes, fullProof))

			require.NoError(t, fr.Verify(delHashes, fullProof, true), "block %d Verify", b)

			bp, err := fr.Prove(delHashes)
			require.NoError(t, err, "block %d Prove", b)
			compatAssertEqualProof(t, fullProof, bp, fmt.Sprintf("block %d Prove", b))

			for i := range bp.Targets {
				gotHash := fr.GetHash(bp.Targets[i])
				require.Equal(t, delHashes[i], gotHash, "block %d GetHash(%d)", b, bp.Targets[i])
			}

			beforeRoot := fr.GetRoots()
			require.Equal(t, bits.OnesCount64(fr.GetNumLeaves()), len(beforeRoot), "block %d root count", b)
			beforeLeaves := fr.GetNumLeaves()

			undoProof := utreexo.Proof{
				Targets: append([]uint64(nil), bp.Targets...),
				Proof:   append([]utreexo.Hash(nil), bp.Proof...),
			}
			undoData = append(undoData, undoBlock{
				proof:     undoProof,
				hashes:    append([]utreexo.Hash(nil), delHashes...),
				prevRoots: beforeRoot,
				adds:      adds,
			})

			require.NoError(t, fr.Modify(adds, delHashes, bp), "block %d Modify", b)
			require.Equal(t, beforeLeaves+uint64(len(adds)), fr.GetNumLeaves(), "block %d numLeaves", b)
			require.Equal(t, full.GetRoots(), fr.GetRoots(), "block %d roots vs full", b)
			require.NoError(t, fr.sanityCheck(), "block %d sanityCheck", b)

			if b%10 == 9 {
				for i := 9; i >= 0; i-- {
					addHashes := make([]utreexo.Hash, len(undoData[i].adds))
					for j, a := range undoData[i].adds {
						addHashes[j] = a.Hash
					}
					require.NoError(t, fr.Undo(addHashes, undoData[i].proof, undoData[i].hashes, undoData[i].prevRoots),
						"block %d undo step %d", b, i)
					require.NoError(t, fr.sanityCheck(), "block %d sanityCheck after undo %d", b, i)
					require.Equal(t, undoData[i].prevRoots, fr.GetRoots(), "block %d roots after undo %d", b, i)
				}

				for i := 0; i < 10; i++ {
					require.NoError(t, fr.Modify(undoData[i].adds, undoData[i].hashes, undoData[i].proof),
						"block %d redo step %d", b, i)
					require.NoError(t, fr.sanityCheck(), "block %d sanityCheck after redo %d", b, i)
				}
				require.Equal(t, full.GetRoots(), fr.GetRoots(), "block %d roots after redo", b)
				undoData = undoData[:0]
			}
		}
	})
}

// FuzzCompatForestChain mirrors FuzzForestChain from utreexo/forest_test.go.
func FuzzCompatForestChain(f *testing.F) {
	f.Add(uint32(3), uint32(0x07), int64(0x07))
	f.Add(uint32(15), uint32(0x0f), int64(0x99))

	f.Fuzz(func(t *testing.T, numAdds, duration uint32, seed int64) {
		if numAdds > 256 || duration > 0xFF {
			return
		}

		sc := newCompatSimChainWithSeed(duration, seed)
		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()
		pollard := utreexo.NewAccumulator()

		for b := 0; b <= 100; b++ {
			adds, _, delHashes := sc.NextBlock(numAdds)

			proof, err := pollard.Prove(delHashes)
			require.NoError(t, err)

			forestProof, err := fr.Prove(delHashes)
			require.NoError(t, err, "block %d forest Prove", b)
			compatAssertEqualProof(t, proof, forestProof, fmt.Sprintf("block %d", b))

			require.NoError(t, fr.Modify(adds, delHashes, forestProof), "block %d forest Modify", b)
			require.NoError(t, pollard.Modify(adds, delHashes, proof), "block %d pollard Modify", b)
			require.Equal(t, pollard.GetRoots(), fr.GetRoots(), "block %d roots", b)
			require.NoError(t, fr.sanityCheck(), "block %d sanityCheck", b)
		}
	})
}

// FuzzCompatTreeBuilding mirrors FuzzTreeBuilding from utreexo/forest_test.go:
// verifies that building a forest by adding empty hashes in place of deleted leaves
// produces the exact same roots as adding all leaves and deleting them over time.
func FuzzCompatTreeBuilding(f *testing.F) {
	f.Add(uint32(3), uint32(0x07), int64(0x07))
	f.Add(uint32(10), uint32(0x0f), int64(0x13))

	f.Fuzz(func(t *testing.T, numAdds, duration uint32, seed int64) {
		if numAdds > 256 || duration > 0xFF {
			return
		}

		sc := newCompatSimChainWithSeed(duration, seed)
		m := utreexo.NewAccumulator()

		const blocks = uint32(100)
		allAdds := make([]utreexo.Leaf, 0, numAdds*blocks)
		allDels := make(map[utreexo.Hash]struct{}, numAdds*blocks)

		for b := uint32(0); b <= blocks; b++ {
			adds, _, delHashes := sc.NextBlock(numAdds)
			allAdds = append(allAdds, adds...)
			for _, delHash := range delHashes {
				allDels[delHash] = struct{}{}
			}
			proof, err := m.Prove(delHashes)
			require.NoError(t, err)
			require.NoError(t, m.Modify(adds, delHashes, proof))
		}

		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()

		for _, add := range allAdds {
			if _, deleted := allDels[add.Hash]; deleted {
				require.NoError(t, fr.Modify([]utreexo.Leaf{{Hash: emptyHash}}, nil, utreexo.Proof{}))
			} else {
				require.NoError(t, fr.Modify([]utreexo.Leaf{add}, nil, utreexo.Proof{}))
			}
		}

		require.Equal(t, m.GetRoots(), fr.GetRoots())
		require.NoError(t, fr.sanityCheck())
	})
}

// FuzzCompatMapPollardTTLs mirrors FuzzMapPollardTTLs from utreexo/mappollard_test.go.
func FuzzCompatMapPollardTTLs(f *testing.F) {
	f.Add(uint32(3), uint32(0x07), int64(0x07))
	f.Add(uint32(20), uint32(0x0f), int64(0x2a))

	f.Fuzz(func(t *testing.T, numAdds, duration uint32, seed int64) {
		if numAdds > 256 || duration > 0xFF {
			return
		}

		sc := newCompatSimChainWithSeed(duration, seed)
		m := utreexo.NewMapPollard(true)
		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()

		leafMap := make(map[utreexo.Hash]int32, 50*numAdds)

		for b := 1; b <= 50; b++ {
			adds, _, delHashes := sc.NextBlock(numAdds)
			for i, add := range adds {
				leafMap[add.Hash] = int32(i)
			}

			proof, err := m.Prove(delHashes)
			require.NoError(t, err)
			origRoots := m.GetRoots()

			createIndex, err := m.ModifyAndReturnTTLs(adds, delHashes, proof)
			require.NoError(t, err)

			forestIndex, err := fr.ModifyAndReturnTTLs(adds, delHashes, proof)
			require.NoError(t, err, "block %d forest ModifyAndReturnTTLs", b)
			if len(createIndex) == 0 {
				require.Empty(t, forestIndex)
			} else {
				require.Equal(t, createIndex, forestIndex, "block %d addIndexes mismatch", b)
			}

			for i, delHash := range delHashes {
				ttlInfo, found := leafMap[delHash]
				require.True(t, found)
				require.Equal(t, ttlInfo, forestIndex[i])
			}

			addHashes := make([]utreexo.Hash, len(adds))
			for i, add := range adds {
				addHashes[i] = add.Hash
			}

			require.NoError(t, m.UndoWithTTLs(addHashes, createIndex, proof, delHashes, origRoots))
			require.NoError(t, fr.Undo(addHashes, proof, delHashes, origRoots), "block %d forest Undo", b)
			require.Equal(t, m.GetRoots(), fr.GetRoots(), "block %d roots after Undo", b)
			require.NoError(t, fr.sanityCheck(), "block %d sanityCheck after Undo", b)

			gotIndex, err := m.ModifyAndReturnTTLs(adds, delHashes, proof)
			require.NoError(t, err)
			require.Equal(t, createIndex, gotIndex)

			gotForestIndex, err := fr.ModifyAndReturnTTLs(adds, delHashes, proof)
			require.NoError(t, err)
			if len(createIndex) == 0 {
				require.Empty(t, gotForestIndex)
			} else {
				require.Equal(t, createIndex, gotForestIndex, "block %d post-undo addIndexes mismatch", b)
			}
			require.Equal(t, m.GetRoots(), fr.GetRoots(), "block %d roots after redo", b)
		}
	})
}

// FuzzCompatGetLeafPosition mirrors FuzzGetLeafPosition from utreexo/pollard_test.go.
func FuzzCompatGetLeafPosition(f *testing.F) {
	f.Add(uint32(3), uint32(0x07), int64(0x07))
	f.Add(uint32(12), uint32(0x0f), int64(0x55))

	f.Fuzz(func(t *testing.T, numAdds, duration uint32, seed int64) {
		if numAdds > 256 || duration > 0xFF {
			return
		}

		sc := newCompatSimChainWithSeed(duration, seed)
		p := utreexo.NewAccumulator()
		mp := utreexo.NewMapPollard(true)
		fr, err := NewMemory(WithWorkers(1))
		require.NoError(t, err)
		defer fr.pool.close()

		live := make(map[utreexo.Hash]struct{})
		deleted := make([]utreexo.Hash, 0)

		for b := 0; b <= 100; b++ {
			adds, _, delHashes := sc.NextBlock(numAdds)
			proof, err := p.Prove(delHashes)
			require.NoError(t, err)

			require.NoError(t, p.Verify(delHashes, proof, false))
			require.NoError(t, mp.Verify(delHashes, proof, false))
			require.NoError(t, fr.Verify(delHashes, proof, false))

			require.NoError(t, p.Modify(adds, delHashes, proof))
			require.NoError(t, mp.Modify(adds, delHashes, proof))
			require.NoError(t, fr.Modify(adds, delHashes, proof))

			for _, h := range delHashes {
				delete(live, h)
				deleted = append(deleted, h)
			}
			for _, a := range adds {
				live[a.Hash] = struct{}{}
			}
		}

		treeRows := fr.GetTreeRows()
		for h := range live {
			pPos, pOk := p.GetLeafPosition(h)
			mpPos, mpOk := mp.GetLeafPosition(h)
			fPos, fOk := fr.GetLeafPosition(h)
			require.True(t, pOk && mpOk && fOk, "live hash missing")
			require.Equal(t, pPos, mpPos)
			wantPos63 := utreexo.TranslatePos(pPos, treeRows, DefaultForestRows)
			require.Equal(t, wantPos63, fPos)
			require.Equal(t, h, fr.GetHash(fPos))
		}
		for _, h := range deleted {
			_, ok := fr.GetLeafPosition(h)
			require.False(t, ok, "deleted hash must not resolve")
		}
		require.NoError(t, fr.sanityCheck())
	})
}
