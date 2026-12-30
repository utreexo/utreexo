//go:build amd64

package forest

import (
	"crypto/sha512"
	"encoding/binary"
	"math/rand"
	"testing"

	"github.com/utreexo/utreexo"
)

func TestSHA512MBParity(t *testing.T) {
	avx2, avx512 := hasCPUFeatures()
	t.Logf("CPU SIMD support: AVX2=%v AVX512=%v", avx2, avx512)

	rng := rand.New(rand.NewSource(42))

	// 1. Test multi-block arbitrary lengths through sha512Block8AVX512 & sha512Block4AVX2
	// against crypto/sha512.Sum512_256.
	var msgs [8][64]byte
	for lane := 0; lane < 8; lane++ {
		rng.Read(msgs[lane][:])
	}
	var want [8][32]byte
	for lane := 0; lane < 8; lane++ {
		want[lane] = sha512.Sum512_256(msgs[lane][:])
	}

	if avx512 {
		state := sha512_256Init8
		var mb [16][8]uint64
		mb[8] = sha512Pad64Word8_8
		mb[15] = sha512Pad64Word15_8
		for lane := 0; lane < 8; lane++ {
			for w := 0; w < 8; w++ {
				mb[w][lane] = binary.BigEndian.Uint64(msgs[lane][w*8 : w*8+8])
			}
		}
		sha512Block8AVX512(&state, &mb)
		for lane := 0; lane < 8; lane++ {
			var got [32]byte
			for w := 0; w < 4; w++ {
				binary.BigEndian.PutUint64(got[w*8:w*8+8], state[w][lane])
			}
			if got != want[lane] {
				t.Fatalf("AVX-512 lane %d mismatch:\n got  %x\n want %x", lane, got, want[lane])
			}
		}
	}

	if avx2 {
		for half := 0; half < 2; half++ {
			state := sha512_256Init4
			var mb [16][4]uint64
			mb[8] = sha512Pad64Word8_4
			mb[15] = sha512Pad64Word15_4
			for lane := 0; lane < 4; lane++ {
				for w := 0; w < 8; w++ {
					mb[w][lane] = binary.BigEndian.Uint64(msgs[half*4+lane][w*8 : w*8+8])
				}
			}
			sha512Block4AVX2(&state, &mb)
			for lane := 0; lane < 4; lane++ {
				var got [32]byte
				for w := 0; w < 4; w++ {
					binary.BigEndian.PutUint64(got[w*8:w*8+8], state[w][lane])
				}
				if got != want[half*4+lane] {
					t.Fatalf("AVX2 lane %d mismatch:\n got  %x\n want %x", half*4+lane, got, want[half*4+lane])
				}
			}
		}
	}

	// 2. Test parentHashBatchNodes across all counts 0..33 for AVX-512, AVX2, and Scalar.
	for _, count := range []int{0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33, 128} {
		var baseNodes [512]utreexo.Hash
		for i := 256; i < 512; i++ {
			rng.Read(baseNodes[i][:])
		}
		parents := make([]uint16, count)
		for i := 0; i < count; i++ {
			parents[i] = uint16(128 + i)
		}

		refNodes := baseNodes
		parentHashBatchNodesScalar(&refNodes, parents)

		if avx512 {
			gotNodes := baseNodes
			parentHashBatchNodesAVX512(&gotNodes, parents)
			for _, p := range parents {
				if gotNodes[p] != refNodes[p] {
					t.Fatalf("parentHashBatchNodesAVX512 count=%d p=%d mismatch", count, p)
				}
			}
		}
		if avx2 {
			gotNodes := baseNodes
			parentHashBatchNodesAVX2(&gotNodes, parents)
			for _, p := range parents {
				if gotNodes[p] != refNodes[p] {
					t.Fatalf("parentHashBatchNodesAVX2 count=%d p=%d mismatch", count, p)
				}
			}
		}
	}

	// 3. Test parentHashBatchLevels across all counts 0..33.
	src := make([]utreexo.Hash, 128)
	for i := range src {
		rng.Read(src[i][:])
	}
	for _, count := range []int{0, 1, 2, 3, 4, 5, 7, 8, 9, 17, 33} {
		parents := make([]uint64, count)
		for i := 0; i < count; i++ {
			parents[i] = uint64(i)
		}
		refDst := make([]utreexo.Hash, 64)
		for _, p := range parents {
			refDst[p] = parentHashNonEmpty(src[p*2], src[p*2+1])
		}
		if avx512 {
			gotDst := make([]utreexo.Hash, 64)
			parentHashBatchLevelsAVX512(src, gotDst, parents)
			for _, p := range parents {
				if gotDst[p] != refDst[p] {
					t.Fatalf("parentHashBatchLevelsAVX512 count=%d p=%d mismatch", count, p)
				}
			}
		}
		if avx2 {
			gotDst := make([]utreexo.Hash, 64)
			parentHashBatchLevelsAVX2(src, gotDst, parents)
			for _, p := range parents {
				if gotDst[p] != refDst[p] {
					t.Fatalf("parentHashBatchLevelsAVX2 count=%d p=%d mismatch", count, p)
				}
			}
		}
	}
}

func BenchmarkParentHashBatch64(b *testing.B) {
	var nodes [512]utreexo.Hash
	rng := rand.New(rand.NewSource(99))
	for i := 256; i < 512; i++ {
		rng.Read(nodes[i][:])
	}
	parents := make([]uint16, 64)
	for i := range parents {
		parents[i] = uint16(128 + i)
	}
	b.Run("Scalar", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			parentHashBatchNodesScalar(&nodes, parents)
		}
	})
	if cpuHasAVX2 {
		b.Run("AVX2_4way", func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				parentHashBatchNodesAVX2(&nodes, parents)
			}
		})
	}
	if cpuHasAVX512 {
		b.Run("AVX512_8way", func(b *testing.B) {
			for i := 0; i < b.N; i++ {
				parentHashBatchNodesAVX512(&nodes, parents)
			}
		})
	}
}
