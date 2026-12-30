package pollard

import (
	"fmt"
	"math/rand"
	"runtime"
	"testing"

	"github.com/utreexo/utreexo"
)

// buildBenchState builds a full reference accumulator of totalLeaves, plus a
// sample block (adds + dels + proof) and a list of cached leaf indices.
func buildBenchFixture(b *testing.B, totalLeaves, cachedCount, blockAdds, blockDels int) (
	baseLeaves []utreexo.Leaf,
	delHashes []utreexo.Hash,
	delProof utreexo.Proof,
	adds []utreexo.Leaf,
	cachedHashes []utreexo.Hash,
) {
	b.Helper()

	rng := rand.New(rand.NewSource(777))
	cachedSet := make(map[int]struct{}, cachedCount)
	for len(cachedSet) < cachedCount {
		cachedSet[rng.Intn(totalLeaves)] = struct{}{}
	}

	baseLeaves = make([]utreexo.Leaf, totalLeaves)
	cachedHashes = make([]utreexo.Hash, 0, cachedCount)
	for i := 0; i < totalLeaves; i++ {
		_, rem := cachedSet[i]
		h := testHash(uint64(i + 1))
		baseLeaves[i] = utreexo.Leaf{Hash: h, Remember: rem}
		if rem {
			cachedHashes = append(cachedHashes, h)
		}
	}

	full := New(WithFull(true))
	if err := full.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
		b.Fatal(err)
	}

	perm := rng.Perm(totalLeaves)[:blockDels]
	delHashes = make([]utreexo.Hash, blockDels)
	for i, idx := range perm {
		delHashes[i] = baseLeaves[idx].Hash
	}
	var err error
	delProof, err = full.Prove(delHashes)
	if err != nil {
		b.Fatal(err)
	}

	adds = testLeaves(uint64(totalLeaves+1), uint64(blockAdds), nil)
	return
}

func BenchmarkModifyAndUndoCSN(b *testing.B) {
	for _, cachedCount := range []int{0, 1000, 10000} {
		totalLeaves := 100000
		blockAdds := 500
		blockDels := 500
		baseLeaves, delHashes, delProof, adds, _ := buildBenchFixture(b, totalLeaves, cachedCount, blockAdds, blockDels)
		addHashes := make([]utreexo.Hash, len(adds))
		for i, a := range adds {
			addHashes[i] = a.Hash
		}

		b.Run(fmt.Sprintf("pollard/cached=%d", cachedCount), func(b *testing.B) {
			p := New()
			if err := p.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
				b.Fatal(err)
			}
			prevRoots := p.GetRoots()

			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if err := p.Modify(adds, delHashes, delProof); err != nil {
					b.Fatal(err)
				}
				if err := p.Undo(addHashes, delProof, delHashes, prevRoots); err != nil {
					b.Fatal(err)
				}
			}
		})

		b.Run(fmt.Sprintf("mappollard/cached=%d", cachedCount), func(b *testing.B) {
			mp := utreexo.NewMapPollard(false)
			if err := mp.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
				b.Fatal(err)
			}
			prevRoots := mp.GetRoots()

			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if err := mp.Ingest(delHashes, delProof); err != nil {
					b.Fatal(err)
				}
				if err := mp.Modify(adds, delHashes, delProof); err != nil {
					b.Fatal(err)
				}
				if err := mp.Undo(addHashes, delProof, delHashes, prevRoots); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkProveCachedCSN(b *testing.B) {
	totalLeaves := 100000
	cachedCount := 5000
	baseLeaves, _, _, _, cachedHashes := buildBenchFixture(b, totalLeaves, cachedCount, 0, 0)
	sample := cachedHashes[:50]

	b.Run("pollard", func(b *testing.B) {
		p := New()
		if err := p.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := p.Prove(sample); err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("mappollard", func(b *testing.B) {
		mp := utreexo.NewMapPollard(false)
		if err := mp.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if _, err := mp.Prove(sample); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func BenchmarkMemoryFootprint(b *testing.B) {
	totalLeaves := 100000
	cachedCount := 10000
	baseLeaves, _, _, _, _ := buildBenchFixture(b, totalLeaves, cachedCount, 0, 0)

	b.Run("pollard", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			runtime.GC()
			var m0, m1 runtime.MemStats
			runtime.ReadMemStats(&m0)

			p := New()
			if err := p.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
				b.Fatal(err)
			}
			runtime.GC()
			runtime.ReadMemStats(&m1)
			liveBytes := int64(m1.HeapAlloc) - int64(m0.HeapAlloc)
			if liveBytes < 0 {
				liveBytes = int64(m1.HeapAlloc)
			}
			b.ReportMetric(float64(liveBytes)/float64(p.NodeCount()), "B/node")
			b.ReportMetric(float64(liveBytes)/(1024*1024), "MB_heap")
			runtime.KeepAlive(p)
		}
	})

	b.Run("mappollard", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			runtime.GC()
			var m0, m1 runtime.MemStats
			runtime.ReadMemStats(&m0)

			mp := utreexo.NewMapPollard(false)
			if err := mp.Modify(baseLeaves, nil, utreexo.Proof{}); err != nil {
				b.Fatal(err)
			}
			runtime.GC()
			runtime.ReadMemStats(&m1)
			liveBytes := int64(m1.HeapAlloc) - int64(m0.HeapAlloc)
			if liveBytes < 0 {
				liveBytes = int64(m1.HeapAlloc)
			}
			b.ReportMetric(float64(liveBytes)/float64(mp.Nodes.Length()), "B/node")
			b.ReportMetric(float64(liveBytes)/(1024*1024), "MB_heap")
			runtime.KeepAlive(mp)
		}
	})
}
