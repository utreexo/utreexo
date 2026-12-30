package forest

import (
	"bufio"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"runtime"
	"runtime/pprof"
	"sort"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
)

type opstreamBlockMeta struct {
	Height        int32    `json:"height"`
	Hash          string   `json:"hash"`
	NumAdds       int      `json:"num_adds"`
	NumDels       int      `json:"num_dels"`
	AddsOffset    int64    `json:"adds_offset"`
	DelsOffset    int64    `json:"dels_offset"`
	PrevNumLeaves uint64   `json:"prev_num_leaves"`
	NewNumLeaves  uint64   `json:"new_num_leaves"`
	NewRoots      []string `json:"new_roots"`
}

func decodeHexHash(t *testing.T, s string) utreexo.Hash {
	t.Helper()
	b, err := hex.DecodeString(s)
	require.NoError(t, err)
	require.Len(t, b, 32)
	// ops.jsonl serializes hashes using chainhash.Hash.String() (reversed hex byte order).
	var h utreexo.Hash
	for i := 0; i < 32; i++ {
		h[i] = b[31-i]
	}
	return h
}

// TestSignet200kRealStream replays all 200,000 real Bitcoin Signet blocks from
// opstream-full-1 (7.605M adds, 4.635M dels), verifying EVERY SINGLE BLOCK's
// Roots and NumLeaves against the captured node ground truth, plus proof verification,
// tip proof-serving latency (batch 1/8/64/512), 1,024-block Undo + Reapply,
// fast posindex.dat reload, and unclean crash rebuild!
//
// Run via:
//
//	UTREEXO_SIGNET_BENCH=1 UTREEXO_OPSTREAM_DIR=/path/to/opstream GOMAXPROCS=8 go test -buildvcs=false -v -timeout 600s -run TestSignet200kRealStream ./forest/...
func TestSignet200kRealStream(t *testing.T) {
	if os.Getenv("UTREEXO_SIGNET_BENCH") == "" {
		t.Skip("set UTREEXO_SIGNET_BENCH=1 to run 200k real Signet stream benchmark")
	}

	opDir := os.Getenv("UTREEXO_OPSTREAM_DIR")
	if opDir == "" {
		t.Skip("set UTREEXO_OPSTREAM_DIR to the Signet opstream directory")
	}
	if _, err := os.Stat(filepath.Join(opDir, "ops.jsonl")); err != nil {
		t.Skipf("opstream not present at %s: %v", opDir, err)
	}

	// Preload adds.bin and dels.bin (~391 MB total) into RAM so timing measures pure Forest work.
	tLoad := time.Now()
	addsRaw, err := os.ReadFile(filepath.Join(opDir, "adds.bin"))
	require.NoError(t, err)
	delsRaw, err := os.ReadFile(filepath.Join(opDir, "dels.bin"))
	require.NoError(t, err)

	opsFile, err := os.Open(filepath.Join(opDir, "ops.jsonl"))
	require.NoError(t, err)
	defer func() { _ = opsFile.Close() }()

	metas := make([]opstreamBlockMeta, 0, 200000)
	scanner := bufio.NewScanner(opsFile)
	scanner.Buffer(make([]byte, 1<<20), 16<<20)
	for scanner.Scan() {
		var m opstreamBlockMeta
		require.NoError(t, json.Unmarshal(scanner.Bytes(), &m))
		metas = append(metas, m)
	}
	require.NoError(t, scanner.Err())
	require.Equal(t, 200000, len(metas))
	t.Logf("Loaded 200k Signet opstream metadata + binaries in %v (GOMAXPROCS=%d)",
		time.Since(tLoad), runtime.GOMAXPROCS(0))

	// Decode expected roots for all 200k blocks outside timed section.
	expectedRoots := make([][]utreexo.Hash, len(metas))
	blockHashes := make([][32]byte, len(metas))
	for i, m := range metas {
		blockHashes[i] = decodeHexHash(t, m.Hash)
		roots := make([]utreexo.Hash, len(m.NewRoots))
		for r, rs := range m.NewRoots {
			roots[r] = decodeHexHash(t, rs)
		}
		expectedRoots[i] = roots
	}

	// Build reusable BlockInputs.
	allBlocks := make([]BlockInput, len(metas))
	for i, m := range metas {
		var adds []utreexo.Leaf
		if m.NumAdds > 0 {
			adds = make([]utreexo.Leaf, m.NumAdds)
			off := m.AddsOffset
			for j := 0; j < m.NumAdds; j++ {
				copy(adds[j].Hash[:], addsRaw[off:off+32])
				off += 32
			}
		}
		var dels []utreexo.Hash
		if m.NumDels > 0 {
			dels = make([]utreexo.Hash, m.NumDels)
			off := m.DelsOffset
			for j := 0; j < m.NumDels; j++ {
				copy(dels[j][:], delsRaw[off:off+32])
				off += 32
			}
		}
		allBlocks[i] = BlockInput{Adds: adds, DelHashes: dels}
	}

	// Optional CPU profile output.
	if profPath := os.Getenv("UTREEXO_CPUPROF"); profPath != "" {
		pf, err := os.Create(profPath)
		require.NoError(t, err)
		require.NoError(t, pprof.StartCPUProfile(pf))
		defer func() {
			pprof.StopCPUProfile()
			_ = pf.Close()
		}()
	}

	dbDir := t.TempDir()
	f, err := Open(dbDir,
		WithMaxCacheMemory(500<<20),
		WithExpectedLiveLeaves(5_000_000), // signet live hint
	)
	require.NoError(t, err)

	runtime.GC()
	var msBefore, msAfter runtime.MemStats
	runtime.ReadMemStats(&msBefore)

	const epochSize = 256
	tStart := time.Now()
	var totalProofHashes uint64
	var totalVerifiedProofs int

	for start := 0; start < len(allBlocks); start += epochSize {
		end := min(start+epochSize, len(allBlocks))
		_, err := f.ApplyBatch(allBlocks[start:end], BatchOptions{
			GenerateProofs: true,
			OnBlock: func(localIdx int, res *BlockResult) error {
				b := start + localIdx
				if res.NumLeaves != metas[b].NewNumLeaves {
					return fmt.Errorf("height %d: numLeaves got %d, want %d",
						metas[b].Height, res.NumLeaves, metas[b].NewNumLeaves)
				}
				wantRoots := expectedRoots[b]
				if len(res.Roots) != len(wantRoots) {
					return fmt.Errorf("height %d: root count got %d, want %d",
						metas[b].Height, len(res.Roots), len(wantRoots))
				}
				for r := range wantRoots {
					if res.Roots[r] != wantRoots[r] {
						return fmt.Errorf("height %d: root[%d] mismatch", metas[b].Height, r)
					}
				}
				totalProofHashes += uint64(len(res.Proof.Proof))

				// Cryptographically verify every 1000th block's proof via utreexo.Verify!
				if b > 0 && b%1000 == 0 && len(allBlocks[b].DelHashes) > 0 {
					prevStump := utreexo.Stump{
						Roots:     expectedRoots[b-1],
						NumLeaves: metas[b].PrevNumLeaves,
					}
					if _, err := utreexo.Verify(prevStump, allBlocks[b].DelHashes, res.Proof); err != nil {
						return fmt.Errorf("height %d proof verify failed: %w", metas[b].Height, err)
					}
					totalVerifiedProofs++
				}
				return nil
			},
		})
		require.NoError(t, err)

		if f.FlushNeeded() {
			require.NoError(t, f.Flush(blockHashes[end-1]))
		}
	}

	// Final Flush at height 200,000.
	tFlush := time.Now()
	require.NoError(t, f.Flush(blockHashes[len(blockHashes)-1]))
	flushDur := time.Since(tFlush)
	replayDur := time.Since(tStart)

	runtime.ReadMemStats(&msAfter)

	// Measure on-disk directory footprint.
	entries, err := os.ReadDir(dbDir)
	require.NoError(t, err)
	var diskTotal int64
	for _, de := range entries {
		info, err := de.Info()
		require.NoError(t, err)
		diskTotal += info.Size()
		t.Logf("  disk file %-22s %10.2f MiB", de.Name(), float64(info.Size())/(1<<20))
	}

	t.Logf("SIGNET 200k REPLAY COMPLETE:")
	t.Logf("  Wall time:       %v (%.0f blocks/s, final flush %v)", replayDur, float64(len(allBlocks))/replayDur.Seconds(), flushDur)
	t.Logf("  Total alloc:     %.2f GiB, mallocs: %d, GC cycles: %d, GC pause total: %v",
		float64(msAfter.TotalAlloc-msBefore.TotalAlloc)/(1<<30),
		msAfter.Mallocs-msBefore.Mallocs,
		msAfter.NumGC-msBefore.NumGC,
		time.Duration(msAfter.PauseTotalNs-msBefore.PauseTotalNs))
	t.Logf("  HeapInuse:       %.2f MiB, Live UTXOs: %d, NumLeaves: %d",
		float64(msAfter.HeapInuse)/(1<<20), f.posIdx.LiveCount(), f.GetNumLeaves())
	t.Logf("  Total disk:      %.2f MiB, Proof hashes emitted: %d (spot-verified %d blocks)",
		float64(diskTotal)/(1<<20), totalProofHashes, totalVerifiedProofs)

	// --- Proof Serving Latency Benchmark at Tip (height 200,000) ---
	// Collect 4,096 distinct live leaves scanning backward from tip.
	liveSample := make([]utreexo.Hash, 0, 4096)
	seen := make(map[utreexo.Hash]struct{}, 4096)
	for b := len(allBlocks) - 1; b >= 0 && len(liveSample) < 4096; b-- {
		for _, a := range allBlocks[b].Adds {
			if a.Hash == emptyHash {
				continue
			}
			if _, ok := seen[a.Hash]; ok {
				continue
			}
			if _, live := f.GetLeafPosition(a.Hash); live {
				seen[a.Hash] = struct{}{}
				liveSample = append(liveSample, a.Hash)
				if len(liveSample) == 4096 {
					break
				}
			}
		}
	}
	require.Equal(t, 4096, len(liveSample))

	for _, batchSz := range []int{1, 8, 64, 512} {
		nReqs := 4096 / batchSz
		iters := 4
		if batchSz == 1 {
			iters = 1
		}
		latencies := make([]time.Duration, 0, nReqs*iters)
		for it := 0; it < iters; it++ {
			for off := 0; off+batchSz <= len(liveSample); off += batchSz {
				q := liveSample[off : off+batchSz]
				t0 := time.Now()
				pr, err := f.Prove(q)
				d := time.Since(t0)
				require.NoError(t, err)
				if it == 0 && off == 0 {
					require.NoError(t, f.Verify(q, pr, false))
				}
				latencies = append(latencies, d)
			}
		}
		sort.Slice(latencies, func(i, j int) bool { return latencies[i] < latencies[j] })
		p50 := latencies[len(latencies)/2]
		p95 := latencies[(len(latencies)*95)/100]
		p99 := latencies[(len(latencies)*99)/100]
		t.Logf("  Prove batch=%3d: p50=%.4f ms  p95=%.4f ms  p99=%.4f ms",
			batchSz, float64(p50.Microseconds())/1000, float64(p95.Microseconds())/1000, float64(p99.Microseconds())/1000)
	}

	// --- 1,024-Block Undo & Reapply Benchmark (heights 200,000 down to 198,977) ---
	const undoWindow = 1024
	undoStartIdx := len(allBlocks) - undoWindow

	tUndoOp := time.Now()
	for b := len(allBlocks) - 1; b >= undoStartIdx; b-- {
		err := f.Undo(make([]utreexo.Hash, len(allBlocks[b].Adds)), utreexo.Proof{}, allBlocks[b].DelHashes, expectedRoots[b-1])
		require.NoError(t, err, "Undo failed at height %d", metas[b].Height)
	}
	undoOpDur := time.Since(tUndoOp)
	tUndoFlush := time.Now()
	require.NoError(t, f.Flush(blockHashes[undoStartIdx-1]))
	undoFlushDur := time.Since(tUndoFlush)

	tReapplyOp := time.Now()
	for b := undoStartIdx; b < len(allBlocks); b++ {
		_, err := f.ModifyAndReturnTTLs(allBlocks[b].Adds, allBlocks[b].DelHashes, utreexo.Proof{})
		require.NoError(t, err)
		require.Equal(t, expectedRoots[b], f.GetRoots())
	}
	reapplyOpDur := time.Since(tReapplyOp)
	tReapplyFlush := time.Now()
	require.NoError(t, f.Flush(blockHashes[len(blockHashes)-1]))
	reapplyFlushDur := time.Since(tReapplyFlush)

	t.Logf("  1024-block Undo:    op=%v  flush=%v  total=%v", undoOpDur, undoFlushDur, undoOpDur+undoFlushDur)
	t.Logf("  1024-block Reapply: op=%v  flush=%v  total=%v", reapplyOpDur, reapplyFlushDur, reapplyOpDur+reapplyFlushDur)

	// --- Clean Close + Fast Reload + Unclean Crash Rebuild ---
	tipHash := blockHashes[len(blockHashes)-1]
	tClose := time.Now()
	require.NoError(t, f.Close(tipHash))
	t.Logf("  Clean Close (w/ posindex.dat): %v", time.Since(tClose))

	tFastOpen := time.Now()
	f2, err := Open(dbDir, WithMaxCacheMemory(500<<20))
	require.NoError(t, err)
	t.Logf("  Fast Open (posindex.dat):      %v", time.Since(tFastOpen))
	require.Equal(t, expectedRoots[len(expectedRoots)-1], f2.GetRoots())
	require.NoError(t, f2.Close(tipHash))

	require.NoError(t, os.Remove(filepath.Join(dbDir, posIndexFileName)))
	tCrashOpen := time.Now()
	f3, err := Open(dbDir, WithMaxCacheMemory(500<<20))
	require.NoError(t, err)
	t.Logf("  Crash Rebuild Open (no snap):  %v", time.Since(tCrashOpen))
	require.Equal(t, expectedRoots[len(expectedRoots)-1], f3.GetRoots())
	require.Equal(t, metas[len(metas)-1].NewNumLeaves, f3.GetNumLeaves())
	require.NoError(t, f3.Close(tipHash))
}

// TestMainnetScaleSynthetic simulates realistic modern Bitcoin mainnet blocks
// (~3,270 adds, ~3,100 dels per block, power-law spend locality: 40% within 1k blocks,
// 40% within 1k-4k blocks, 20% long-tail uniform across full history) to measure
// throughput, CPU profile (SHA-512/256 share for Phase 6 gate), and disk/RAM scaling
// under GOMAXPROCS=8 (4C/8T consumer hardware).
//
// Run via:
//
//	UTREEXO_MAINNET_SYNTH=1 GOMAXPROCS=8 go test -buildvcs=false -v -timeout 600s -run TestMainnetScaleSynthetic ./forest/...
func TestMainnetScaleSynthetic(t *testing.T) {
	if os.Getenv("UTREEXO_MAINNET_SYNTH") == "" {
		t.Skip("set UTREEXO_MAINNET_SYNTH=1 to run mainnet-scale synthetic benchmark")
	}

	const (
		numBlocks    = 4096 // 16 epochs of 256 blocks -> ~13.4M adds, ~12.4M dels
		epochSize    = 256
		addsPerBlock = 3270
		delsPerBlock = 3100
	)

	rng := rand.New(rand.NewSource(943013))
	dbDir := t.TempDir()
	f, err := Open(dbDir, WithMaxCacheMemory(1<<30), WithExpectedLiveLeaves(2_000_000))
	require.NoError(t, err)
	defer func() { _ = f.Close([32]byte{}) }()

	if profPath := os.Getenv("UTREEXO_SYNTH_CPUPROF"); profPath != "" {
		pf, err := os.Create(profPath)
		require.NoError(t, err)
		require.NoError(t, pprof.StartCPUProfile(pf))
		defer func() {
			pprof.StopCPUProfile()
			_ = pf.Close()
		}()
	}

	// Maintain live pool in creation order so power-law spend locality matches mainnet:
	// 40% from last ~1,000 blocks, 40% from last ~4,000 blocks, 20% uniform across all history.
	live := make([]utreexo.Hash, 0, numBlocks*200+500000)
	nextSeed := uint64(1)

	var totalForestDur time.Duration
	var totalFlushDur time.Duration
	var totalGenDur time.Duration
	var totalAdds, totalDels, totalProofHashes uint64

	runtime.GC()
	var msBefore, msAfter runtime.MemStats
	runtime.ReadMemStats(&msBefore)

	for start := 0; start < numBlocks; start += epochSize {
		tGen := time.Now()
		blocks := make([]BlockInput, epochSize)
		for b := 0; b < epochSize; b++ {
			var dels []utreexo.Hash
			if len(live) > delsPerBlock+10000 {
				dels = make([]utreexo.Hash, delsPerBlock)
				for d := 0; d < delsPerBlock; d++ {
					n := len(live)
					r := rng.Intn(100)
					var idx int
					switch {
					case r < 40 && n > 1000*addsPerBlock:
						idx = n - 1 - rng.Intn(1000*addsPerBlock)
					case r < 80 && n > 4000*addsPerBlock:
						idx = n - 1 - rng.Intn(4000*addsPerBlock)
					case r < 40:
						span := min(n, 100000)
						idx = n - 1 - rng.Intn(span)
					default:
						idx = rng.Intn(n)
					}
					dels[d] = live[idx]
					live[idx] = live[n-1]
					live = live[:n-1]
				}
			}

			adds := make([]utreexo.Leaf, addsPerBlock)
			for a := 0; a < addsPerBlock; a++ {
				h := makeTestHash(nextSeed)
				nextSeed++
				adds[a] = utreexo.Leaf{Hash: h}
				live = append(live, h)
			}
			blocks[b] = BlockInput{Adds: adds, DelHashes: dels}
			totalAdds += uint64(len(adds))
			totalDels += uint64(len(dels))
		}
		totalGenDur += time.Since(tGen)

		tApply := time.Now()
		_, err := f.ApplyBatch(blocks, BatchOptions{
			GenerateProofs: true,
			OnBlock: func(_ int, res *BlockResult) error {
				totalProofHashes += uint64(len(res.Proof.Proof))
				return nil
			},
		})
		require.NoError(t, err)
		totalForestDur += time.Since(tApply)

		if f.FlushNeeded() {
			tFl := time.Now()
			require.NoError(t, f.Flush(makeBestHash(uint64(start+epochSize))))
			totalFlushDur += time.Since(tFl)
		}
	}

	tFl := time.Now()
	require.NoError(t, f.Flush(makeBestHash(numBlocks)))
	totalFlushDur += time.Since(tFl)

	runtime.ReadMemStats(&msAfter)

	var diskTotal int64
	entries, err := os.ReadDir(dbDir)
	require.NoError(t, err)
	for _, de := range entries {
		info, _ := de.Info()
		diskTotal += info.Size()
	}

	totalWork := totalForestDur + totalFlushDur
	blkPerSec := float64(numBlocks) / totalWork.Seconds()
	// Extrapolate 943,000 mainnet blocks at modern full-block rate (~3,270 adds / 3,100 dels).
	// (Conservative upper bound since early mainnet blocks 0..350k are much smaller.)
	estMainnetHours := (943000.0 / blkPerSec) / 3600.0

	t.Logf("MAINNET-SCALE SYNTHETIC (%d modern blocks, GOMAXPROCS=%d):", numBlocks, runtime.GOMAXPROCS(0))
	t.Logf("  Adds: %d, Dels: %d, Live at end: %d, Proof hashes: %d", totalAdds, totalDels, f.posIdx.LiveCount(), totalProofHashes)
	t.Logf("  ApplyBatch time: %v, Flush time: %v, Total Forest time: %v (gen=%v)",
		totalForestDur, totalFlushDur, totalWork, totalGenDur)
	t.Logf("  Throughput: %.1f modern blocks/s -> conservative 943k-block mainnet upper bound: %.2f hours",
		blkPerSec, estMainnetHours)
	t.Logf("  TotalAlloc: %.2f GiB, GC cycles: %d, GC pause: %v, Disk: %.2f MiB",
		float64(msAfter.TotalAlloc-msBefore.TotalAlloc)/(1<<30),
		msAfter.NumGC-msBefore.NumGC,
		time.Duration(msAfter.PauseTotalNs-msBefore.PauseTotalNs),
		float64(diskTotal)/(1<<20))
}
