package forest

import (
	"encoding/binary"
	"math/rand"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

// makeCollidingHash constructs a hash with identical bytes 0..8 as base (same
// 72-bit shard+tag), differing only in bytes 9..31.
func makeCollidingHash(base utreexo.Hash, suffix uint64) utreexo.Hash {
	h := base
	binary.LittleEndian.PutUint64(h[9:17], suffix)
	h[31] ^= byte(suffix) ^ 0x5A
	if h == base {
		h[31] ^= 0x01
	}
	return h
}

func TestPosIndexInsertDeleteStressAndNoTombstones(t *testing.T) {
	rng := rand.New(rand.NewSource(2026))
	idx := newPosIndex(0) // start at tiny 16 slots/shard to force many doublings

	ref := make(map[utreexo.Hash]uint64)
	byPos := make(map[uint64]utreexo.Hash)
	var liveKeys []utreexo.Hash

	readLeaf := func(lp uint64) (utreexo.Hash, error) {
		return byPos[lp], nil
	}

	nextPos := uint64(0)
	// Run 500k insert/delete/get ops keeping ~10k live to exercise heavy churn
	// (50x complete table turnover) and prove backward-shift deletion leaves zero tombstones.
	const totalOps = 500_000
	for step := 0; step < totalOps; step++ {
		if len(liveKeys) < 2000 || (len(liveKeys) < 12000 && rng.Intn(100) < 55) {
			h := makeTestHash(nextPos + 1)
			packed := packPosAddIndex(nextPos, int32(step%1000))
			byPos[nextPos] = h
			require.NoError(t, idx.Insert(h, packed, readLeaf))
			ref[h] = packed
			liveKeys = append(liveKeys, h)
			nextPos++
		} else {
			k := rng.Intn(len(liveKeys))
			h := liveKeys[k]
			liveKeys[k] = liveKeys[len(liveKeys)-1]
			liveKeys = liveKeys[:len(liveKeys)-1]

			packed := ref[h]
			ok, err := idx.Delete(h, readLeaf)
			require.NoError(t, err)
			require.True(t, ok)
			delete(ref, h)
			delete(byPos, unpackLeafPos(packed))
		}

		if step%50000 == 49999 {
			require.Equal(t, uint64(len(ref)), idx.LiveCount())
			// Spot-check random live and dead keys.
			for j := 0; j < 64 && len(liveKeys) > 0; j++ {
				h := liveKeys[rng.Intn(len(liveKeys))]
				got, ok, err := idx.GetVerified(h, readLeaf)
				require.NoError(t, err)
				require.True(t, ok)
				require.Equal(t, ref[h], got)
			}
		}
	}

	// Verify every remaining live key AND verify max probe length stayed bounded
	// (no tombstone degradation after ~245k deletions).
	require.Equal(t, uint64(len(ref)), idx.LiveCount())
	for h, want := range ref {
		got, ok, err := idx.GetVerified(h, readLeaf)
		require.NoError(t, err)
		require.True(t, ok)
		require.Equal(t, want, got)
	}

	maxProbe := uint64(0)
	for si := range idx.shards {
		sh := &idx.shards[si]
		mask := uint64(len(sh.slots)) - 1
		var nonEmpty uint64
		for i, sl := range sh.slots {
			if sl.tag == 0 {
				continue
			}
			nonEmpty++
			d := (uint64(i) - (sl.tag & mask)) & mask
			if d > maxProbe {
				maxProbe = d
			}
		}
		require.Equal(t, sh.count, nonEmpty, "shard %d count mismatch", si)
	}
	require.Less(t, maxProbe, uint64(32), "probe distance degraded: %d", maxProbe)

	// Delete every remaining entry and verify every shard returns cleanly to count=0.
	for _, h := range liveKeys {
		ok, err := idx.Delete(h, readLeaf)
		require.NoError(t, err)
		require.True(t, ok)
	}
	require.Zero(t, idx.LiveCount())
	for si := range idx.shards {
		require.Zero(t, idx.shards[si].count)
		require.Empty(t, idx.shards[si].overflow)
	}
}

func TestPosIndexTagCollisionOverflowAndRemap(t *testing.T) {
	idx := newPosIndex(0)
	byPos := make(map[uint64]utreexo.Hash)
	readLeaf := func(lp uint64) (utreexo.Hash, error) {
		return byPos[lp], nil
	}

	// Case 1: 3-way 72-bit tag collision (identical bytes 0..8).
	base := makeTestHash(777)
	c1 := base
	c2 := makeCollidingHash(base, 1)
	c3 := makeCollidingHash(base, 2)
	fake := makeCollidingHash(base, 999)

	p1 := packPosAddIndex(10, 1)
	p2 := packPosAddIndex(20, 2)
	p3 := packPosAddIndex(30, 3)

	byPos[10] = c1
	byPos[20] = c2
	byPos[30] = c3

	require.NoError(t, idx.Insert(c1, p1, readLeaf))
	// Before collision, fake with same 72-bit tag MUST be rejected by GetVerified!
	_, ok, err := idx.GetVerified(fake, readLeaf)
	require.NoError(t, err)
	require.False(t, ok, "72-bit prefix false positive must be rejected by GetVerified")
	// Delete of fake MUST fail and leave c1 intact!
	deleted, err := idx.Delete(fake, readLeaf)
	require.NoError(t, err)
	require.False(t, deleted)

	// Insert c2 -> triggers readback & promotes both c1 and c2 to overflow!
	require.NoError(t, idx.Insert(c2, p2, readLeaf))
	require.Equal(t, uint64(2), idx.LiveCount())
	require.Len(t, idx.shards[base[0]].overflow, 2)

	// Insert c3 -> joins existing overflow bucket!
	require.NoError(t, idx.Insert(c3, p3, readLeaf))
	require.Equal(t, uint64(3), idx.LiveCount())
	require.Len(t, idx.shards[base[0]].overflow, 3)

	// Exact duplicate overwrite inside overflow must not inflate count.
	p2New := packPosAddIndex(25, 7)
	byPos[25] = c2
	require.NoError(t, idx.Insert(c2, p2New, readLeaf))
	require.Equal(t, uint64(3), idx.LiveCount())

	// Lookups for all 3 succeed with exact values; fake returns false.
	for k, want := range map[utreexo.Hash]uint64{c1: p1, c2: p2New, c3: p3} {
		got, needsVerify, found := idx.Get(k)
		require.True(t, found)
		require.False(t, needsVerify, "overflow hit already verified 32B key")
		require.Equal(t, want, got)
	}
	_, _, found := idx.Get(fake)
	require.False(t, found)

	// Trigger shard growth while overflow slot is present -> overflow must survive!
	for i := uint64(0); i < 64; i++ {
		var h utreexo.Hash
		h[0] = base[0]
		binary.LittleEndian.PutUint64(h[1:9], i+10000)
		pos := 100 + i
		byPos[pos] = h
		require.NoError(t, idx.Insert(h, packPosAddIndex(pos, 0), readLeaf))
	}
	for k, want := range map[utreexo.Hash]uint64{c1: p1, c2: p2New, c3: p3} {
		got, ok, err := idx.GetVerified(k, readLeaf)
		require.NoError(t, err)
		require.True(t, ok)
		require.Equal(t, want, got)
	}

	// Delete c1, c2, c3 one by one -> after last one, overflow slot and map vanish.
	for _, k := range []utreexo.Hash{c1, c2, c3} {
		ok, err := idx.Delete(k, readLeaf)
		require.NoError(t, err)
		require.True(t, ok)
	}
	require.Nil(t, idx.shards[base[0]].overflow)
	for _, k := range []utreexo.Hash{c1, c2, c3} {
		_, ok, err := idx.GetVerified(k, readLeaf)
		require.NoError(t, err)
		require.False(t, ok)
	}

	// Case 2: 0 -> 1 tag remap collision (bytes 1..8 all zero vs little-endian 1).
	var zeroTag, oneTag utreexo.Hash
	zeroTag[0] = 0x42
	zeroTag[31] = 0xAA
	oneTag[0] = 0x42
	oneTag[1] = 1
	oneTag[31] = 0xBB
	require.Equal(t, uint64(1), hashTag(zeroTag))
	require.Equal(t, uint64(1), hashTag(oneTag))

	byPos[500] = zeroTag
	byPos[501] = oneTag
	require.NoError(t, idx.Insert(zeroTag, packPosAddIndex(500, 0), readLeaf))
	require.NoError(t, idx.Insert(oneTag, packPosAddIndex(501, 1), readLeaf))
	g0, ok0, err := idx.GetVerified(zeroTag, readLeaf)
	require.NoError(t, err)
	require.True(t, ok0)
	require.Equal(t, uint64(500), unpackLeafPos(g0))
	g1, ok1, err := idx.GetVerified(oneTag, readLeaf)
	require.NoError(t, err)
	require.True(t, ok1)
	require.Equal(t, uint64(501), unpackLeafPos(g1))
}

// TestForestFalsePositive72BitPrefixRejection tests end-to-end that a forged
// 32-byte hash sharing the exact 72-bit (shard+tag) prefix of a real leaf is
// rejected by GetLeafPosition, Prove, Modify, and Verify, and that inserting two
// real leaves with identical 72-bit prefixes works cleanly through Forest!
func TestForestFalsePositive72BitPrefixRejection(t *testing.T) {
	f, err := NewMemory()
	require.NoError(t, err)

	// Add enough leaves so real leaf lives in a full tile (tile 0) AND another in tail tile (tile 1).
	adds := makeSeqLeaves(0, 260)
	require.NoError(t, f.Modify(adds, nil, utreexo.Proof{}))

	for _, realLeaf := range []utreexo.Hash{adds[10].Hash, adds[258].Hash} {
		fake := makeCollidingHash(realLeaf, 12345)

		// 1. GetLeafPosition rejects fake.
		_, ok := f.GetLeafPosition(fake)
		require.False(t, ok, "GetLeafPosition must reject 72-bit prefix false positive")

		// 2. Prove rejects fake.
		_, err := f.Prove([]utreexo.Hash{fake})
		require.Error(t, err, "Prove must reject 72-bit prefix false positive")

		// 3. Modify rejects fake atomically.
		rootsBefore := f.GetRoots()
		require.Error(t, f.Modify(nil, []utreexo.Hash{fake}, utreexo.Proof{}))
		require.Equal(t, rootsBefore, f.GetRoots())

		// 4. Verify rejects fake even when given the real leaf's valid proof!
		realProof, err := f.Prove([]utreexo.Hash{realLeaf})
		require.NoError(t, err)
		require.NoError(t, f.Verify([]utreexo.Hash{realLeaf}, realProof, false))
		require.Error(t, f.Verify([]utreexo.Hash{fake}, realProof, false))
	}

	// Now actually insert a colliding real leaf into Forest -> triggers overflow promotion!
	real1 := adds[10].Hash
	real2 := makeCollidingHash(real1, 42)
	require.NoError(t, f.Modify([]utreexo.Leaf{{Hash: real2}}, nil, utreexo.Proof{}))

	// Both real1 and real2 must resolve, prove, verify, and delete cleanly!
	p1, ok1 := f.GetLeafPosition(real1)
	p2, ok2 := f.GetLeafPosition(real2)
	require.True(t, ok1 && ok2)
	require.NotEqual(t, p1, p2)
	require.Equal(t, real1, f.GetHash(p1))
	require.Equal(t, real2, f.GetHash(p2))

	pr, err := f.Prove([]utreexo.Hash{real1, real2})
	require.NoError(t, err)
	require.NoError(t, f.Verify([]utreexo.Hash{real1, real2}, pr, false))

	stump := utreexo.Stump{Roots: f.GetRoots(), NumLeaves: f.GetNumLeaves()}
	_, err = stump.Update([]utreexo.Hash{real1, real2}, nil, pr)
	require.NoError(t, err)
	require.NoError(t, f.Modify(nil, []utreexo.Hash{real1, real2}, utreexo.Proof{}))
	require.Equal(t, stump.Roots, f.GetRoots())
}

func TestPosIndexSnapshotRoundTripAndCorruption(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "posindex.dat")

	idx := newPosIndex(0)
	byPos := make(map[uint64]utreexo.Hash)
	readLeaf := func(lp uint64) (utreexo.Hash, error) { return byPos[lp], nil }

	for i := uint64(0); i < 5000; i++ {
		h := makeTestHash(i + 1)
		byPos[i] = h
		require.NoError(t, idx.Insert(h, packPosAddIndex(i, int32(i%50)), readLeaf))
	}
	// Also insert an explicit 72-bit collision so overflow map persistence is tested!
	c := makeCollidingHash(byPos[7], 99)
	byPos[5000] = c
	require.NoError(t, idx.Insert(c, packPosAddIndex(5000, 12), readLeaf))

	var bestHash [32]byte
	bestHash[0] = 0xDE
	bestHash[31] = 0xAD
	require.NoError(t, idx.WriteSnapshot(path, 7, bestHash))

	// Valid reload matches every entry including overflow.
	idx2 := newPosIndex(0)
	loaded, err := idx2.ReadSnapshot(path, 7, bestHash)
	require.NoError(t, err)
	require.True(t, loaded)
	require.Equal(t, idx.LiveCount(), idx2.LiveCount())
	for pos, h := range byPos {
		got, ok, err := idx2.GetVerified(h, readLeaf)
		require.NoError(t, err)
		require.True(t, ok)
		require.Equal(t, pos, unpackLeafPos(got))
	}

	// Wrong bestHash or wrong gen must return loaded=false without error.
	var wrongHash [32]byte
	wrongHash[0] = 0xFF
	idx3 := newPosIndex(0)
	loaded, err = idx3.ReadSnapshot(path, 7, wrongHash)
	require.NoError(t, err)
	require.False(t, loaded)
	loaded, err = idx3.ReadSnapshot(path, 8, bestHash)
	require.NoError(t, err)
	require.False(t, loaded)
}

func BenchmarkPosIndexSingleLookup(b *testing.B) {
	const numKeys = 1 << 20 // 1M live keys (~4096/shard)
	idx := newPosIndex(numKeys)
	keys := make([]utreexo.Hash, numKeys)
	for i := range keys {
		keys[i] = makeTestHash(uint64(i + 1))
		_ = idx.Insert(keys[i], packPosAddIndex(uint64(i), 0), nil)
	}

	// Also measure GC scan pause with 1M entries (noscan flat slices -> near-zero).
	t0 := time.Now()
	runtime.GC()
	gcDur := time.Since(t0)
	b.ReportMetric(float64(gcDur.Microseconds()), "gc_us")

	b.ResetTimer()
	var sink uint64
	for i := 0; i < b.N; i++ {
		v, _, _ := idx.Get(keys[i&(numKeys-1)])
		sink ^= v
	}
	_ = sink
}

func BenchmarkPosIndexShardedBatchLookup(b *testing.B) {
	const numKeys = 1 << 20 // 1M live keys
	idx := newPosIndex(numKeys)

	var shardKeys [posShardCount][]utreexo.Hash
	for i := 0; i < numKeys; i++ {
		h := makeTestHash(uint64(i + 1))
		_ = idx.Insert(h, packPosAddIndex(uint64(i), 0), nil)
		shardKeys[h[0]] = append(shardKeys[h[0]], h)
	}

	workers := runtime.GOMAXPROCS(0)
	b.ResetTimer()
	for iter := 0; iter < b.N; iter++ {
		var wg sync.WaitGroup
		wg.Add(workers)
		for w := 0; w < workers; w++ {
			go func(wid int) {
				defer wg.Done()
				var sum uint64
				for s := wid; s < posShardCount; s += workers {
					sh := &idx.shards[s]
					for _, h := range shardKeys[s] {
						v, _, _ := sh.get(h)
						sum ^= v
					}
				}
				_ = sum
			}(w)
		}
		wg.Wait()
	}
	opsPerSec := float64(b.N) * float64(numKeys) / b.Elapsed().Seconds()
	b.ReportMetric(opsPerSec/1e6, "Mops/s")
}
