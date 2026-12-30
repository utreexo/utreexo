package forest

import (
	"crypto/sha256"
	"encoding/binary"
	"math/rand"
	"sync"
	"testing"

	"github.com/utreexo/utreexo"
)

func makeTestLeafHash(seed uint64) utreexo.Hash {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], seed)
	return sha256.Sum256(buf[:])
}

// generateSyntheticBlocks creates a deterministic sequence of blocks with adds,
// intra-block/cross-block spends, and occasional empty blocks.
func generateSyntheticBlocks(seed int64, numBlocks int, minAdds, maxAdds int) []BlockInput {
	rng := rand.New(rand.NewSource(seed))
	blocks := make([]BlockInput, numBlocks)
	var live []utreexo.Hash
	var nextID uint64 = 1

	for b := 0; b < numBlocks; b++ {
		var dels []utreexo.Hash
		if len(live) > 0 && b%7 != 0 {
			nDel := rng.Intn(min(len(live), maxAdds+2))
			if nDel > 0 {
				dels = make([]utreexo.Hash, nDel)
				for i := 0; i < nDel; i++ {
					pick := rng.Intn(len(live))
					dels[i] = live[pick]
					live[pick] = live[len(live)-1]
					live = live[:len(live)-1]
				}
			}
		}

		nAdd := minAdds
		if maxAdds > minAdds {
			nAdd += rng.Intn(maxAdds - minAdds + 1)
		}
		if b%13 == 0 {
			nAdd = 0
		}
		var adds []utreexo.Leaf
		if nAdd > 0 {
			adds = make([]utreexo.Leaf, nAdd)
			for i := 0; i < nAdd; i++ {
				h := makeTestLeafHash(nextID)
				nextID++
				adds[i] = utreexo.Leaf{Hash: h}
				live = append(live, h)
			}
		}

		blocks[b] = BlockInput{
			Adds:      adds,
			DelHashes: dels,
		}
	}
	return blocks
}

func assertProofEqual(t *testing.T, blk int, want, got utreexo.Proof) {
	t.Helper()
	if len(want.Targets) != len(got.Targets) {
		t.Fatalf("block %d: targets len got %d, want %d", blk, len(got.Targets), len(want.Targets))
	}
	for i := range want.Targets {
		if want.Targets[i] != got.Targets[i] {
			t.Fatalf("block %d target[%d]: got %d, want %d", blk, i, got.Targets[i], want.Targets[i])
		}
	}
	if len(want.Proof) != len(got.Proof) {
		t.Fatalf("block %d: proof len got %d, want %d", blk, len(got.Proof), len(want.Proof))
	}
	for i := range want.Proof {
		if want.Proof[i] != got.Proof[i] {
			t.Fatalf("block %d proof[%d]: got %x, want %x", blk, i, got.Proof[i], want.Proof[i])
		}
	}
}

func assertRootsEqual(t *testing.T, label string, want, got []utreexo.Hash) {
	t.Helper()
	if len(want) != len(got) {
		t.Fatalf("%s: roots len got %d, want %d", label, len(got), len(want))
	}
	for i := range want {
		if want[i] != got[i] {
			t.Fatalf("%s root[%d]: got %x, want %x", label, i, got[i], want[i])
		}
	}
}

// TestBulkWindowParity verifies single-window and multi-window (1, 2, 5 windows)
// bit-for-bit parity against sequential Prove + ModifyAndReturnTTLs and ApplyBatch.
func TestBulkWindowParity(t *testing.T) {
	blocks := generateSyntheticBlocks(101, 200, 1, 25)

	// Reference 1: sequential Prove + ModifyAndReturnTTLs.
	refSeq, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	seqProofs := make([]utreexo.Proof, len(blocks))
	seqRoots := make([][]utreexo.Hash, len(blocks))
	seqLeaves := make([]uint64, len(blocks))
	seqAddIdxs := make([][]int32, len(blocks))
	for b, blk := range blocks {
		p, err := refSeq.Prove(blk.DelHashes)
		if err != nil {
			t.Fatalf("seq Prove block %d: %v", b, err)
		}
		idxs, err := refSeq.ModifyAndReturnTTLs(blk.Adds, blk.DelHashes, p)
		if err != nil {
			t.Fatalf("seq Modify block %d: %v", b, err)
		}
		seqProofs[b] = p
		seqRoots[b] = refSeq.GetRoots()
		seqLeaves[b] = refSeq.GetNumLeaves()
		seqAddIdxs[b] = idxs
	}

	// Reference 2: ApplyBatch.
	refBatch, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	batchRes, err := refBatch.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
	if err != nil {
		t.Fatalf("ApplyBatch: %v", err)
	}

	for _, numWindows := range []int{1, 2, 5} {
		t.Run("windows_"+string(rune('0'+numWindows)), func(t *testing.T) {
			f, err := Open(t.TempDir(), WithMaxCacheMemory(4<<20))
			if err != nil {
				t.Fatal(err)
			}
			defer func() { _ = f.Close([32]byte{}) }()

			winSize := (len(blocks) + numWindows - 1) / numWindows
			for wIdx := 0; wIdx < numWindows; wIdx++ {
				lo := wIdx * winSize
				hi := min(lo+winSize, len(blocks))
				if lo >= hi {
					break
				}

				sess, err := f.BeginBulkWindow(BulkOptions{
					GenerateProofs:  true,
					NumStripes:      8,
					BlockBucketSize: 17,
				})
				if err != nil {
					t.Fatalf("BeginBulkWindow %d: %v", wIdx, err)
				}

				// Ingest in multiple sub-batches.
				var gotAddIdxs [][]int32
				for subLo := lo; subLo < hi; subLo += 11 {
					subHi := min(subLo+11, hi)
					idxs, err := sess.IngestBatch(blocks[subLo:subHi])
					if err != nil {
						t.Fatalf("IngestBatch [%d..%d): %v", subLo, subHi, err)
					}
					gotAddIdxs = append(gotAddIdxs, idxs...)
				}

				win, err := sess.SealPass1()
				if err != nil {
					t.Fatalf("SealPass1: %v", err)
				}

				nextExpected := 0
				err = win.Execute(func(startBlk, endBlk int, results []BlockResult) error {
					if startBlk != nextExpected {
						t.Fatalf("out-of-order callback: got %d, want %d", startBlk, nextExpected)
					}
					nextExpected = endBlk
					for i, res := range results {
						absB := lo + startBlk + i
						if res.NumLeaves != seqLeaves[absB] {
							t.Fatalf("block %d numLeaves: got %d, want %d", absB, res.NumLeaves, seqLeaves[absB])
						}
						assertRootsEqual(t, "bulk vs seq", seqRoots[absB], res.Roots)
						assertRootsEqual(t, "bulk vs batch", batchRes[absB].Roots, res.Roots)
						assertProofEqual(t, absB, seqProofs[absB], res.Proof)
						assertProofEqual(t, absB, batchRes[absB].Proof, res.Proof)
						if len(gotAddIdxs[startBlk+i]) != len(seqAddIdxs[absB]) {
							t.Fatalf("block %d addIndexes len: got %d, want %d", absB, len(gotAddIdxs[startBlk+i]), len(seqAddIdxs[absB]))
						}
						for k := range seqAddIdxs[absB] {
							if gotAddIdxs[startBlk+i][k] != seqAddIdxs[absB][k] {
								t.Fatalf("block %d addIndex[%d]: got %d, want %d", absB, k, gotAddIdxs[startBlk+i][k], seqAddIdxs[absB][k])
							}
						}
					}
					return nil
				})
				if err != nil {
					t.Fatalf("Execute window %d: %v", wIdx, err)
				}
				if nextExpected != hi-lo {
					t.Fatalf("window %d callback covered %d blocks, want %d", wIdx, nextExpected, hi-lo)
				}
				if err := win.Close(); err != nil {
					t.Fatalf("win.Close: %v", err)
				}
				var h [32]byte
				h[0] = byte(wIdx + 1)
				if err := f.Flush(h); err != nil {
					t.Fatalf("Flush window %d: %v", wIdx, err)
				}
			}

			if f.GetNumLeaves() != refSeq.GetNumLeaves() {
				t.Fatalf("final numLeaves: got %d, want %d", f.GetNumLeaves(), refSeq.GetNumLeaves())
			}
			assertRootsEqual(t, "final roots", refSeq.GetRoots(), f.GetRoots())
		})
	}
}

// TestBulkWindowWatermarkBoundaries explicitly exercises:
//   - partial tail tiles (rows 0..7)
//   - partial tail chunks (rows 8..15)
//   - all-empty-leaf blocks (emptyHash adds)
//   - blocks straddling 256-leaf tile and 65,536-leaf chunk boundaries (> 2 full chunks!)
func TestBulkWindowWatermarkBoundaries(t *testing.T) {
	rng := rand.New(rand.NewSource(777))
	var blocks []BlockInput
	var live []utreexo.Hash
	var nextID uint64 = 1

	// Build ~140,000 leaves (> 2 full 65,536-leaf chunks) across ~70 blocks so we
	// cross chunk 0 -> chunk 1 -> chunk 2, including partial tail tiles, partial
	// tail chunks, all-empty-leaf blocks, and a block straddling 65,536!
	for b := 0; b < 72; b++ {
		var dels []utreexo.Hash
		if len(live) > 10 && b%3 != 0 {
			nDel := min(len(live), 45)
			dels = make([]utreexo.Hash, nDel)
			for i := 0; i < nDel; i++ {
				pick := rng.Intn(len(live))
				dels[i] = live[pick]
				live[pick] = live[len(live)-1]
				live = live[:len(live)-1]
			}
		}

		var adds []utreexo.Leaf
		switch b {
		case 5, 34:
			// All-empty-leaf block crossing tile boundary!
			adds = make([]utreexo.Leaf, 300)
		case 12:
			// 0 adds, 0 dels completely empty block.
		case 32:
			// Straddle exact 65,536 boundary with a mix of real and empty leaves.
			adds = make([]utreexo.Leaf, 3500)
			for i := range adds {
				if i%10 == 0 {
					continue // emptyHash
				}
				h := makeTestLeafHash(nextID)
				nextID++
				adds[i] = utreexo.Leaf{Hash: h}
				live = append(live, h)
			}
		default:
			nAdd := 2100 + rng.Intn(200)
			adds = make([]utreexo.Leaf, nAdd)
			for i := range adds {
				h := makeTestLeafHash(nextID)
				nextID++
				adds[i] = utreexo.Leaf{Hash: h}
				live = append(live, h)
			}
		}

		blocks = append(blocks, BlockInput{Adds: adds, DelHashes: dels})
	}

	ref, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	wantRes, err := ref.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
	if err != nil {
		t.Fatalf("ref ApplyBatch: %v", err)
	}

	gotF, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	sess, err := gotF.BeginBulkWindow(BulkOptions{
		GenerateProofs:    true,
		NumStripes:        16,
		BlockBucketSize:   10,
		ExpectedNewLeaves: 150_000,
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sess.IngestBatch(blocks); err != nil {
		t.Fatal(err)
	}
	win, err := sess.SealPass1()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = win.Close() }()

	if err := win.Execute(func(startBlk, endBlk int, results []BlockResult) error {
		for i, res := range results {
			b := startBlk + i
			if res.NumLeaves != wantRes[b].NumLeaves {
				t.Fatalf("block %d numLeaves: got %d, want %d", b, res.NumLeaves, wantRes[b].NumLeaves)
			}
			assertRootsEqual(t, "watermark roots", wantRes[b].Roots, res.Roots)
			assertProofEqual(t, b, wantRes[b].Proof, res.Proof)
		}
		return nil
	}); err != nil {
		t.Fatalf("Execute: %v", err)
	}

	assertRootsEqual(t, "final watermark roots", ref.GetRoots(), gotF.GetRoots())
}

// TestBulkWindowOverlappedPass1 exercises Window W+1's Pass 1 running
// concurrently with Window W's Execute under -race, INCLUDING a forced
// synthetic 72-bit posIdx tag collision pointing at a leaf born inside Window W!
func TestBulkWindowOverlappedPass1(t *testing.T) {
	// Construct two distinct 32-byte hashes sharing identical bytes [0..8]
	// (the exact 8-bit shard + 64-bit Robin Hood tag = 72-bit tag collision!).
	var colA, colB utreexo.Hash
	for i := 0; i < 9; i++ {
		colA[i] = byte(0x42 + i)
		colB[i] = byte(0x42 + i)
	}
	colA[31] = 0xAA
	colB[31] = 0xBB

	win0Blocks := generateSyntheticBlocks(202, 80, 10, 40)
	// Inject colA into Window 0 (kept live across Window 0).
	win0Blocks[10].Adds = append(win0Blocks[10].Adds, utreexo.Leaf{Hash: colA})

	win1Blocks := generateSyntheticBlocks(303, 80, 10, 40)
	// Offset hashes in win1Blocks so they don't collide accidentally with win0Blocks,
	// then inject colB (collides 72-bit tag with colA in Window 0!) and later spend both!
	for b := range win1Blocks {
		for i := range win1Blocks[b].Adds {
			win1Blocks[b].Adds[i].Hash[30] ^= 0x55
		}
		for i := range win1Blocks[b].DelHashes {
			win1Blocks[b].DelHashes[i][30] ^= 0x55
		}
	}
	win1Blocks[5].Adds = append(win1Blocks[5].Adds, utreexo.Leaf{Hash: colB})
	win1Blocks[40].DelHashes = append(win1Blocks[40].DelHashes, colA, colB)

	allBlocks := append(append([]BlockInput(nil), win0Blocks...), win1Blocks...)
	ref, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	wantRes, err := ref.ApplyBatch(allBlocks, BatchOptions{GenerateProofs: true})
	if err != nil {
		t.Fatalf("ref ApplyBatch: %v", err)
	}

	f, err := Open(t.TempDir(), WithMaxCacheMemory(4<<20))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = f.Close([32]byte{}) }()

	// Window 0 Pass 1.
	sess0, err := f.BeginBulkWindow(BulkOptions{
		GenerateProofs:  true,
		NumStripes:      8,
		BlockBucketSize: 16,
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sess0.IngestBatch(win0Blocks); err != nil {
		t.Fatal(err)
	}
	win0, err := sess0.SealPass1()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = win0.Close() }()

	// Launch Window 0 Execute concurrently with Window 1 Pass 1!
	var wg sync.WaitGroup
	var exec0Err error
	wg.Add(1)
	go func() {
		defer wg.Done()
		exec0Err = win0.Execute(func(startBlk, endBlk int, results []BlockResult) error {
			for i, res := range results {
				b := startBlk + i
				assertRootsEqual(t, "win0 roots", wantRes[b].Roots, res.Roots)
				assertProofEqual(t, b, wantRes[b].Proof, res.Proof)
			}
			return nil
		})
	}()

	// Window 1 Pass 1 runs OVERLAPPED with Window 0 Execute and forces the 72-bit
	// tag collision (colB vs colA born inside Window 0)!
	sess1, err := f.BeginNextBulkWindow(win0, BulkOptions{
		GenerateProofs:  true,
		NumStripes:      8,
		BlockBucketSize: 16,
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sess1.IngestBatch(win1Blocks[:20]); err != nil {
		t.Fatalf("win1 IngestBatch part 1 (72-bit collision): %v", err)
	}
	if _, err := sess1.IngestBatch(win1Blocks[20:]); err != nil {
		t.Fatalf("win1 IngestBatch part 2: %v", err)
	}
	win1, err := sess1.SealPass1()
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = win1.Close() }()

	wg.Wait()
	if exec0Err != nil {
		t.Fatalf("win0.Execute: %v", exec0Err)
	}

	if err := win1.Execute(func(startBlk, endBlk int, results []BlockResult) error {
		for i, res := range results {
			b := len(win0Blocks) + startBlk + i
			assertRootsEqual(t, "win1 roots", wantRes[b].Roots, res.Roots)
			assertProofEqual(t, b, wantRes[b].Proof, res.Proof)
		}
		return nil
	}); err != nil {
		t.Fatalf("win1.Execute: %v", err)
	}

	assertRootsEqual(t, "overlapped final roots", ref.GetRoots(), f.GetRoots())
	if f.GetNumLeaves() != ref.GetNumLeaves() {
		t.Fatalf("overlapped final numLeaves: got %d, want %d", f.GetNumLeaves(), ref.GetNumLeaves())
	}
}

// TestBulkWindowInvalidDelAtomicity verifies that missing, double-spent, or
// 72-bit-tag-colliding corrupted delHashes abort cleanly (via Pass 1 or Pass 2
// check32 / 256-bit checksum) without mutating Forest at all.
func TestBulkWindowInvalidDelAtomicity(t *testing.T) {
	seedBlocks := generateSyntheticBlocks(404, 30, 5, 15)
	f, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := f.ApplyBatch(seedBlocks, BatchOptions{GenerateProofs: true}); err != nil {
		t.Fatal(err)
	}

	origLeaves := f.GetNumLeaves()
	origRoots := f.GetRoots()
	origLiveCount := f.posIdx.LiveCount()

	// Pick any live leaf from seedBlocks to craft bogus delHashes.
	var liveLeaf utreexo.Hash
	for _, blk := range seedBlocks {
		for _, a := range blk.Adds {
			if _, ok := f.GetLeafPosition(a.Hash); ok {
				liveLeaf = a.Hash
				break
			}
		}
		if liveLeaf != emptyHash {
			break
		}
	}
	if liveLeaf == emptyHash {
		t.Fatal("expected at least one live leaf in seedBlocks")
	}

	// Case 1: Missing delHash aborts in Pass 1 + Abort() leaves Forest unchanged.
	t.Run("missing_del_pass1", func(t *testing.T) {
		sess, err := f.BeginBulkWindow(BulkOptions{GenerateProofs: true})
		if err != nil {
			t.Fatal(err)
		}
		// Ingest one valid block first, then one invalid block.
		if _, err := sess.IngestBatch([]BlockInput{{Adds: []utreexo.Leaf{{Hash: makeTestLeafHash(999999)}}}}); err != nil {
			t.Fatal(err)
		}
		_, err = sess.IngestBatch([]BlockInput{{DelHashes: []utreexo.Hash{makeTestLeafHash(888888)}}})
		if err == nil {
			t.Fatal("expected error for missing delHash")
		}
		if err := sess.Abort(); err != nil {
			t.Fatalf("Abort: %v", err)
		}
		if f.GetNumLeaves() != origLeaves || f.posIdx.LiveCount() != origLiveCount {
			t.Fatalf("forest mutated after Pass 1 abort: leaves=%d/%d live=%d/%d",
				f.GetNumLeaves(), origLeaves, f.posIdx.LiveCount(), origLiveCount)
		}
		assertRootsEqual(t, "after pass1 abort", origRoots, f.GetRoots())
	})

	// Case 2: Corrupted delHash with matching 72-bit tag AND matching check32
	// (only byte 31 differs) passes Pass 1 & check32, then MUST abort via Pass 2
	// 256-bit delSum checksum without mutating Forest!
	t.Run("corrupt_del_pass2_256bit_checksum", func(t *testing.T) {
		bogus := liveLeaf
		bogus[31] ^= 0x01 // same [0..8] 72-bit tag AND same [9..12] check32!

		sess, err := f.BeginBulkWindow(BulkOptions{GenerateProofs: true})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := sess.IngestBatch([]BlockInput{
			{Adds: []utreexo.Leaf{{Hash: makeTestLeafHash(777777)}}, DelHashes: []utreexo.Hash{bogus}},
		}); err != nil {
			t.Fatalf("expected Pass 1 to accept 72-bit tag match before Pass 2 256-bit check, got: %v", err)
		}
		win, err := sess.SealPass1()
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = win.Close() }()

		if err := win.Execute(nil); err == nil {
			t.Fatal("expected Pass 2 256-bit checksum error for corrupted delHash")
		}
		if f.GetNumLeaves() != origLeaves || f.posIdx.LiveCount() != origLiveCount {
			t.Fatalf("forest mutated after Pass 2 checksum abort: leaves=%d/%d live=%d/%d",
				f.GetNumLeaves(), origLeaves, f.posIdx.LiveCount(), origLiveCount)
		}
		assertRootsEqual(t, "after pass2 abort", origRoots, f.GetRoots())
		if _, ok := f.GetLeafPosition(liveLeaf); !ok {
			t.Fatal("original liveLeaf missing from posIdx after Pass 2 abort rollback")
		}
	})

	// Case 3: Corrupted delHash with matching 72-bit tag but differing check32
	// aborts immediately in Pass 2 check32 check!
	t.Run("corrupt_del_pass2_check32", func(t *testing.T) {
		bogus := liveLeaf
		bogus[10] ^= 0x01 // same [0..8] 72-bit tag, different check32!

		sess, err := f.BeginBulkWindow(BulkOptions{GenerateProofs: true})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := sess.IngestBatch([]BlockInput{{DelHashes: []utreexo.Hash{bogus}}}); err != nil {
			t.Fatalf("IngestBatch: %v", err)
		}
		win, err := sess.SealPass1()
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = win.Close() }()

		if err := win.Execute(nil); err == nil {
			t.Fatal("expected Pass 2 check32 error")
		}
		if f.GetNumLeaves() != origLeaves || f.posIdx.LiveCount() != origLiveCount {
			t.Fatalf("forest mutated after check32 abort")
		}
		assertRootsEqual(t, "after check32 abort", origRoots, f.GetRoots())
	})
}

// TestBulkWindowPrunedAndUndo verifies GenerateRoots-only (pruned catch-up),
// full fast-forward (GenerateProofs: false, GenerateRoots: false), Flush +
// reopen integrity, and full genesis-to-tip Undo after bulk build!
func TestBulkWindowPrunedAndUndo(t *testing.T) {
	blocks := generateSyntheticBlocks(505, 120, 5, 30)

	ref, err := NewMemory()
	if err != nil {
		t.Fatal(err)
	}
	wantRes, err := ref.ApplyBatch(blocks, BatchOptions{GenerateProofs: true})
	if err != nil {
		t.Fatal(err)
	}

	// Subtest 1: Pruned mode (GenerateProofs: false, GenerateRoots: true) + Flush + Reopen + full Undo to genesis!
	t.Run("pruned_roots_flush_reopen_undo", func(t *testing.T) {
		dir := t.TempDir()
		f, err := Open(dir, WithMaxCacheMemory(4<<20))
		if err != nil {
			t.Fatal(err)
		}

		sess, err := f.BeginBulkWindow(BulkOptions{
			GenerateProofs:  false,
			GenerateRoots:   true,
			NumStripes:      8,
			BlockBucketSize: 20,
		})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := sess.IngestBatch(blocks); err != nil {
			t.Fatal(err)
		}
		win, err := sess.SealPass1()
		if err != nil {
			t.Fatal(err)
		}
		if err := win.Execute(func(startBlk, endBlk int, results []BlockResult) error {
			for i, res := range results {
				b := startBlk + i
				if len(res.Proof.Targets) != 0 || len(res.Proof.Proof) != 0 {
					t.Fatalf("block %d expected empty proof in pruned mode", b)
				}
				if res.NumLeaves != wantRes[b].NumLeaves {
					t.Fatalf("block %d numLeaves mismatch", b)
				}
				assertRootsEqual(t, "pruned roots", wantRes[b].Roots, res.Roots)
			}
			return nil
		}); err != nil {
			t.Fatalf("Execute: %v", err)
		}
		if err := win.Close(); err != nil {
			t.Fatal(err)
		}

		var tipHash [32]byte
		tipHash[0] = 0x99
		if err := f.Close(tipHash); err != nil {
			t.Fatal(err)
		}

		// Reopen and verify exact state + full genesis-to-tip Undo!
		f2, err := Open(dir, WithMaxCacheMemory(4<<20))
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = f2.Close([32]byte{}) }()

		assertRootsEqual(t, "reopened roots", ref.GetRoots(), f2.GetRoots())
		if f2.GetNumLeaves() != ref.GetNumLeaves() {
			t.Fatalf("reopened numLeaves: got %d, want %d", f2.GetNumLeaves(), ref.GetNumLeaves())
		}

		for b := len(blocks) - 1; b >= 0; b-- {
			var prevRoots []utreexo.Hash
			if b > 0 {
				prevRoots = wantRes[b-1].Roots
			}
			addHashes := make([]utreexo.Hash, len(blocks[b].Adds))
			for i, a := range blocks[b].Adds {
				addHashes[i] = a.Hash
			}
			if err := f2.Undo(addHashes, wantRes[b].Proof, blocks[b].DelHashes, prevRoots); err != nil {
				t.Fatalf("Undo block %d: %v", b, err)
			}
			assertRootsEqual(t, "undo roots", prevRoots, f2.GetRoots())
		}
		if f2.GetNumLeaves() != 0 {
			t.Fatalf("expected 0 leaves after full undo, got %d", f2.GetNumLeaves())
		}
	})

	// Subtest 2: Fast-forward mode (GenerateProofs: false, GenerateRoots: false).
	t.Run("fast_forward_mode", func(t *testing.T) {
		f, err := NewMemory()
		if err != nil {
			t.Fatal(err)
		}
		sess, err := f.BeginBulkWindow(BulkOptions{
			GenerateProofs: false,
			GenerateRoots:  false,
			NumStripes:     8,
		})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := sess.IngestBatch(blocks); err != nil {
			t.Fatal(err)
		}
		win, err := sess.SealPass1()
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = win.Close() }()

		if err := win.Execute(nil); err != nil {
			t.Fatal(err)
		}
		assertRootsEqual(t, "fast-forward final roots", ref.GetRoots(), f.GetRoots())
		if f.GetNumLeaves() != ref.GetNumLeaves() {
			t.Fatalf("fast-forward numLeaves: got %d, want %d", f.GetNumLeaves(), ref.GetNumLeaves())
		}
	})
}
