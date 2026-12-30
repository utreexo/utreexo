package pollard

import (
	"bytes"
	"math/bits"
	"math/rand"
	"testing"

	"github.com/stretchr/testify/require"
	"github.com/utreexo/utreexo"
	"github.com/utreexo/utreexo/forest"
)

type blockUndoRecord struct {
	prevRoots []utreexo.Hash
	adds      []utreexo.Leaf
	addHashes []utreexo.Hash
	delHashes []utreexo.Hash
	proof     utreexo.Proof
	// liveBefore snapshots the live UTXO set right before this block so tests can
	// verify every surviving cached leaf after multi-block reorgs.
	liveBefore []utreexo.Hash
}

// TestParityFullModeVsReferences runs a 120-block randomized chain with
// multi-block reorgs comparing pollard.Pollard (full mode) bit-for-bit against
// utreexo.Pollard, utreexo.MapPollard, utreexo.Stump, and forest.Forest.
func TestParityFullModeVsReferences(t *testing.T) {
	t.Parallel()

	rng := rand.New(rand.NewSource(42))

	p := New(WithFull(true))
	refP := utreexo.NewAccumulator()
	refMP := utreexo.NewMapPollard(true)
	refF, err := forest.NewMemory(forest.WithWorkers(1))
	require.NoError(t, err)
	var refStump utreexo.Stump

	var live []utreexo.Hash
	var history []blockUndoRecord
	nextSeed := uint64(1)

	verifyAllParity := func(label string, checkExhaustiveGetHash bool) {
		t.Helper()

		require.NoError(t, p.sanityCheck(), label)
		require.Equal(t, refP.GetNumLeaves(), p.GetNumLeaves(), "%s: NumLeaves", label)
		require.Equal(t, refP.GetTreeRows(), p.GetTreeRows(), "%s: TreeRows", label)
		require.Equal(t, refP.GetRoots(), p.GetRoots(), "%s: Roots vs utreexo.Pollard", label)
		require.Equal(t, refMP.GetRoots(), p.GetRoots(), "%s: Roots vs MapPollard", label)
		require.Equal(t, refF.GetRoots(), p.GetRoots(), "%s: Roots vs forest.Forest", label)
		require.Equal(t, refStump.Roots, p.GetRoots(), "%s: Roots vs Stump", label)
		require.Equal(t, len(live), p.CachedLeaves(), "%s: CachedLeaves", label)

		// Verify GetLeafPosition and GetHash parity on every live leaf.
		for _, h := range live {
			pos, ok := p.GetLeafPosition(h)
			require.True(t, ok, "%s: missing live leaf", label)
			fPos, fOk := refF.GetLeafPosition(h)
			require.True(t, fOk, "%s: forest missing live leaf", label)
			require.Equal(t, fPos, pos, "%s: GetLeafPosition mismatch vs forest", label)
			require.Equal(t, h, p.GetHash(pos), "%s: GetHash(GetLeafPosition)", label)
		}

		if checkExhaustiveGetHash && p.GetNumLeaves() > 0 && p.GetTreeRows() <= 8 {
			tr := p.GetTreeRows()
			maxPos := uint64(2<<tr) - 1
			for pos := uint64(0); pos < maxPos; pos++ {
				pos63 := utreexo.TranslatePos(pos, tr, DefaultForestRows)
				require.Equal(t, refF.GetHash(pos63), p.GetHash(pos63),
					"%s: GetHash mismatch at pos63=%d", label, pos63)
			}
		}

		// Prove random subset in unsorted caller order and verify bit-for-bit equality.
		if len(live) > 0 {
			k := 1 + rng.Intn(min(len(live), 24))
			perm := rng.Perm(len(live))[:k]
			subset := make([]utreexo.Hash, k)
			for i, pi := range perm {
				subset[i] = live[pi]
			}
			gotProof, err := p.Prove(subset)
			require.NoError(t, err, label)
			wantP, err := refP.Prove(subset)
			require.NoError(t, err, label)
			wantF, err := refF.Prove(subset)
			require.NoError(t, err, label)
			require.Equal(t, wantP, gotProof, "%s: Prove mismatch vs utreexo.Pollard", label)
			require.Equal(t, wantF, gotProof, "%s: Prove mismatch vs forest.Forest", label)
			require.NoError(t, p.Verify(subset, gotProof, false), label)
		}
	}

	applyBlock := func(adds []utreexo.Leaf, delHashes []utreexo.Hash, label string) {
		t.Helper()

		prevRoots := p.GetRoots()
		pr, err := p.Prove(delHashes)
		require.NoError(t, err, label)
		refPr, err := refP.Prove(delHashes)
		require.NoError(t, err, label)
		require.Equal(t, refPr, pr, "%s: pre-modify Prove mismatch", label)

		liveCopy := append([]utreexo.Hash(nil), live...)
		addHashes := make([]utreexo.Hash, len(adds))
		for i, a := range adds {
			addHashes[i] = a.Hash
		}

		require.NoError(t, p.Modify(adds, delHashes, pr), label)
		require.NoError(t, refP.Modify(adds, delHashes, pr), label)
		require.NoError(t, refMP.Modify(adds, delHashes, pr), label)
		require.NoError(t, refF.Modify(adds, delHashes, pr), label)
		_, err = refStump.Update(delHashes, addHashes, pr)
		require.NoError(t, err, label)

		// Update live slice.
		if len(delHashes) > 0 {
			delSet := make(map[utreexo.Hash]struct{}, len(delHashes))
			for _, h := range delHashes {
				delSet[h] = struct{}{}
			}
			kept := live[:0]
			for _, h := range live {
				if _, gone := delSet[h]; !gone {
					kept = append(kept, h)
				}
			}
			live = kept
		}
		live = append(live, addHashes...)

		history = append(history, blockUndoRecord{
			prevRoots:  prevRoots,
			adds:       adds,
			addHashes:  addHashes,
			delHashes:  delHashes,
			proof:      pr,
			liveBefore: liveCopy,
		})
	}

	for b := 0; b < 120; b++ {
		numAdds := uint64(rng.Intn(12))
		adds := testLeaves(nextSeed, numAdds, nil)
		nextSeed += numAdds

		var delHashes []utreexo.Hash
		if len(live) > 0 {
			maxDels := len(live)
			// Occasionally delete ALL live leaves to exercise zombie roots!
			var numDels int
			if b%17 == 16 {
				numDels = maxDels
			} else {
				numDels = rng.Intn(min(maxDels, 10) + 1)
			}
			perm := rng.Perm(len(live))[:numDels]
			delHashes = make([]utreexo.Hash, numDels)
			for i, pi := range perm {
				delHashes[i] = live[pi]
			}
		}

		applyBlock(adds, delHashes, "connect")
		verifyAllParity("connect", b < 30)

		// Every 20 blocks, perform a multi-block reorg (undo 1..8 blocks), verify
		// parity at every undo step, then re-apply the same blocks!
		if b > 0 && b%20 == 19 {
			depth := 1 + rng.Intn(min(len(history), 8))
			undone := make([]blockUndoRecord, depth)
			for u := 0; u < depth; u++ {
				rec := history[len(history)-1]
				history = history[:len(history)-1]
				undone[depth-1-u] = rec

				require.NoError(t, p.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, refP.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, refMP.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, refF.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				refStump = utreexo.Stump{
					Roots:     append([]utreexo.Hash(nil), rec.prevRoots...),
					NumLeaves: p.GetNumLeaves(),
				}
				live = append([]utreexo.Hash(nil), rec.liveBefore...)
				verifyAllParity("undo", b < 30)
			}
			// Re-apply all undone blocks.
			for _, rec := range undone {
				applyBlock(rec.adds, rec.delHashes, "reapply")
				verifyAllParity("reapply", false)
			}
		}
	}
}

// TestParityCSNRandomCachingPruningReorgs stresses a realistic CSN Pollard with
// partial caching, dynamic Verify(..., true) ingestion, Prune, VerifyPartialProof,
// MakeProofFull, serialization, and deep reorgs (both Undo and UndoAndRemember),
// alongside a roots-only Pollard verifying zero node bloat.
func TestParityCSNRandomCachingPruningReorgs(t *testing.T) {
	t.Parallel()

	rng := rand.New(rand.NewSource(20261229))

	csn := New()
	csnRemUndo := New() // uses UndoAndRemember on reorgs
	rootsOnly := New()
	refFull := New(WithFull(true))

	var live []utreexo.Hash
	csnCached := make(map[utreexo.Hash]struct{})
	csnRemCached := make(map[utreexo.Hash]struct{})
	var history []blockUndoRecord
	nextSeed := uint64(1)

	verifyCSN := func(label string) {
		t.Helper()

		wantRoots := refFull.GetRoots()
		wantLeaves := refFull.GetNumLeaves()

		for name, p := range map[string]*Pollard{
			"csn":        csn,
			"csnRemUndo": csnRemUndo,
			"rootsOnly":  rootsOnly,
			"refFull":    refFull,
		} {
			require.NoError(t, p.sanityCheck(), "%s/%s", label, name)
			require.Equal(t, wantLeaves, p.GetNumLeaves(), "%s/%s numLeaves", label, name)
			require.Equal(t, wantRoots, p.GetRoots(), "%s/%s roots", label, name)
		}

		// Roots-only CSN must NEVER leak cached leaves or internal nodes.
		require.Equal(t, 0, rootsOnly.CachedLeaves(), "%s: rootsOnly cached", label)
		require.LessOrEqual(t, rootsOnly.NodeCount(), bits.OnesCount64(wantLeaves), "%s: rootsOnly nodes", label)

		// Verify exact cached set and bit-for-bit proof parity for csn and csnRemUndo.
		checkCachedSet := func(name string, p *Pollard, expected map[utreexo.Hash]struct{}) {
			t.Helper()
			require.Equal(t, len(expected), p.CachedLeaves(), "%s/%s cached count", label, name)
			if len(expected) == 0 {
				return
			}
			hashes := make([]utreexo.Hash, 0, len(expected))
			for h := range expected {
				pos, ok := p.GetLeafPosition(h)
				require.True(t, ok, "%s/%s missing expected cached leaf", label, name)
				refPos, refOk := refFull.GetLeafPosition(h)
				require.True(t, refOk, "%s/%s ref missing cached leaf", label, name)
				require.Equal(t, refPos, pos, "%s/%s pos mismatch", label, name)
				hashes = append(hashes, h)
			}
			gotProof, err := p.Prove(hashes)
			require.NoError(t, err, "%s/%s Prove", label, name)
			wantProof, err := refFull.Prove(hashes)
			require.NoError(t, err, "%s/%s ref Prove", label, name)
			require.Equal(t, wantProof, gotProof, "%s/%s proof mismatch", label, name)
			require.NoError(t, refFull.Verify(hashes, gotProof, false), "%s/%s verify", label, name)
		}

		checkCachedSet("csn", csn, csnCached)
		checkCachedSet("csnRemUndo", csnRemUndo, csnRemCached)
	}

	for b := 0; b < 200; b++ {
		numAdds := uint64(rng.Intn(18))
		adds := testLeaves(nextSeed, numAdds, func(uint64) bool {
			return rng.Intn(4) == 0 // remember ~25% of newly added leaves
		})
		nextSeed += numAdds
		addHashes := make([]utreexo.Hash, len(adds))
		addsNoRem := make([]utreexo.Leaf, len(adds))
		for i, a := range adds {
			addHashes[i] = a.Hash
			addsNoRem[i] = utreexo.Leaf{Hash: a.Hash, Remember: false}
		}

		var delHashes []utreexo.Hash
		if len(live) > 0 {
			numDels := rng.Intn(min(len(live), 15) + 1)
			if b%29 == 28 {
				numDels = len(live) // empty all roots periodically
			}
			perm := rng.Perm(len(live))[:numDels]
			delHashes = make([]utreexo.Hash, numDels)
			for i, pi := range perm {
				delHashes[i] = live[pi]
			}
		}

		prevRoots := refFull.GetRoots()
		blockProof, err := refFull.Prove(delHashes)
		require.NoError(t, err)

		// Verify block proof on all CSNs before Modify.
		require.NoError(t, csn.Verify(delHashes, blockProof, false))
		require.NoError(t, rootsOnly.Verify(delHashes, blockProof, false))

		liveBefore := append([]utreexo.Hash(nil), live...)

		require.NoError(t, csn.Modify(adds, delHashes, blockProof))
		require.NoError(t, csnRemUndo.Modify(adds, delHashes, blockProof))
		require.NoError(t, rootsOnly.Modify(addsNoRem, delHashes, blockProof))
		require.NoError(t, refFull.Modify(adds, delHashes, blockProof))

		// Update expected live & cached sets.
		if len(delHashes) > 0 {
			delSet := make(map[utreexo.Hash]struct{}, len(delHashes))
			for _, h := range delHashes {
				delSet[h] = struct{}{}
				delete(csnCached, h)
				delete(csnRemCached, h)
			}
			kept := live[:0]
			for _, h := range live {
				if _, gone := delSet[h]; !gone {
					kept = append(kept, h)
				}
			}
			live = kept
		}
		for _, a := range adds {
			live = append(live, a.Hash)
			if a.Remember {
				csnCached[a.Hash] = struct{}{}
				csnRemCached[a.Hash] = struct{}{}
			}
		}

		history = append(history, blockUndoRecord{
			prevRoots:  prevRoots,
			adds:       adds,
			addHashes:  addHashes,
			delHashes:  delHashes,
			proof:      blockProof,
			liveBefore: liveBefore,
		})

		// Randomly ingest (cache) some currently uncached live leaves via
		// VerifyPartialProof (with remember=true) or Verify(..., true)!
		if len(live) > 0 && rng.Intn(2) == 0 {
			k := 1 + rng.Intn(min(len(live), 6))
			perm := rng.Perm(len(live))[:k]
			toCache := make([]utreexo.Hash, k)
			for i, pi := range perm {
				toCache[i] = live[pi]
			}
			pr, err := refFull.Prove(toCache)
			require.NoError(t, err)

			if rng.Intn(2) == 0 {
				missing := csn.GetMissingPositions(pr.Targets)
				missingH := make([]utreexo.Hash, len(missing))
				for i, pos := range missing {
					missingH[i] = refFull.GetHash(pos)
				}
				require.NoError(t, csn.VerifyPartialProof(pr.Targets, toCache, missingH, true))
			} else {
				require.NoError(t, csn.Verify(toCache, pr, true))
			}
			require.NoError(t, csnRemUndo.Ingest(toCache, pr))
			for _, h := range toCache {
				csnCached[h] = struct{}{}
				csnRemCached[h] = struct{}{}
			}
		}

		// Randomly prune some cached leaves (simulating mempool eviction).
		if len(csnCached) > 0 && rng.Intn(3) == 0 {
			var toPrune []utreexo.Hash
			for h := range csnCached {
				if rng.Intn(4) == 0 {
					toPrune = append(toPrune, h)
				}
			}
			if len(toPrune) > 0 {
				require.NoError(t, csn.Prune(toPrune))
				require.NoError(t, csnRemUndo.Prune(toPrune))
				for _, h := range toPrune {
					delete(csnCached, h)
					delete(csnRemCached, h)
				}
			}
		}

		verifyCSN("block")

		// Periodically exercise serialization round-trip on csn!
		if b%35 == 34 {
			var buf bytes.Buffer
			w, err := csn.WriteTo(&buf)
			require.NoError(t, err)
			require.Equal(t, int64(csn.SerializeSize()), w)
			r, restored, err := RestoreFrom(&buf)
			require.NoError(t, err)
			require.Equal(t, w, r)
			csn = restored
			verifyCSN("after-restore")
		}

		// Periodically perform a deep reorg (undo 1..10 blocks, then connect an
		// alternate fork of 1..5 brand-new blocks)!
		if b > 0 && b%25 == 24 {
			depth := 1 + rng.Intn(min(len(history), 10))
			for u := 0; u < depth; u++ {
				rec := history[len(history)-1]
				history = history[:len(history)-1]

				require.NoError(t, csn.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, csnRemUndo.UndoAndRemember(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, rootsOnly.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
				require.NoError(t, refFull.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))

				live = append([]utreexo.Hash(nil), rec.liveBefore...)
				for _, ah := range rec.addHashes {
					delete(csnCached, ah)
					delete(csnRemCached, ah)
				}
				for _, dh := range rec.delHashes {
					csnRemCached[dh] = struct{}{}
				}

				verifyCSN("reorg-undo")
			}

			// Connect an alternate fork of 3 fresh blocks on top of the fork point!
			for f := 0; f < 3; f++ {
				fAdds := testLeaves(nextSeed, uint64(1+rng.Intn(8)), func(uint64) bool {
					return rng.Intn(3) == 0
				})
				nextSeed += uint64(len(fAdds))
				fAddH := make([]utreexo.Hash, len(fAdds))
				fAddsNoRem := make([]utreexo.Leaf, len(fAdds))
				for i, a := range fAdds {
					fAddH[i] = a.Hash
					fAddsNoRem[i] = utreexo.Leaf{Hash: a.Hash}
				}
				var fDels []utreexo.Hash
				if len(live) > 0 {
					nd := rng.Intn(min(len(live), 6) + 1)
					perm := rng.Perm(len(live))[:nd]
					fDels = make([]utreexo.Hash, nd)
					for i, pi := range perm {
						fDels[i] = live[pi]
					}
				}
				prevR := refFull.GetRoots()
				fProof, err := refFull.Prove(fDels)
				require.NoError(t, err)
				liveBefore := append([]utreexo.Hash(nil), live...)

				require.NoError(t, csn.Modify(fAdds, fDels, fProof))
				require.NoError(t, csnRemUndo.Modify(fAdds, fDels, fProof))
				require.NoError(t, rootsOnly.Modify(fAddsNoRem, fDels, fProof))
				require.NoError(t, refFull.Modify(fAdds, fDels, fProof))

				if len(fDels) > 0 {
					delSet := make(map[utreexo.Hash]struct{}, len(fDels))
					for _, h := range fDels {
						delSet[h] = struct{}{}
						delete(csnCached, h)
						delete(csnRemCached, h)
					}
					kept := live[:0]
					for _, h := range live {
						if _, gone := delSet[h]; !gone {
							kept = append(kept, h)
						}
					}
					live = kept
				}
				for _, a := range fAdds {
					live = append(live, a.Hash)
					if a.Remember {
						csnCached[a.Hash] = struct{}{}
						csnRemCached[a.Hash] = struct{}{}
					}
				}
				history = append(history, blockUndoRecord{
					prevRoots:  prevR,
					adds:       fAdds,
					addHashes:  fAddH,
					delHashes:  fDels,
					proof:      fProof,
					liveBefore: liveBefore,
				})
				verifyCSN("reorg-fork")
			}
		}
	}
}

func FuzzPollardChainAndReorg(f *testing.F) {
	f.Add(uint8(4), uint8(12), int64(1))
	f.Add(uint8(8), uint8(20), int64(42))
	f.Add(uint8(1), uint8(15), int64(999))
	f.Add(uint8(15), uint8(10), int64(12345))

	f.Fuzz(func(t *testing.T, maxAdds uint8, blocks uint8, seed int64) {
		if blocks == 0 || blocks > 40 {
			blocks = (blocks % 40) + 1
		}
		if maxAdds > 32 {
			maxAdds = maxAdds % 33
		}

		rng := rand.New(rand.NewSource(seed))
		csn := New()
		full := New(WithFull(true))
		ref := utreexo.NewAccumulator()

		var live []utreexo.Hash
		cached := make(map[utreexo.Hash]struct{})
		var history []blockUndoRecord
		nextSeed := uint64(1)

		for b := uint8(0); b < blocks; b++ {
			nAdds := uint64(rng.Intn(int(maxAdds) + 1))
			adds := testLeaves(nextSeed, nAdds, func(uint64) bool { return rng.Intn(3) == 0 })
			nextSeed += nAdds
			addHashes := make([]utreexo.Hash, len(adds))
			for i, a := range adds {
				addHashes[i] = a.Hash
			}

			var dels []utreexo.Hash
			if len(live) > 0 {
				nd := rng.Intn(min(len(live), int(maxAdds)+2) + 1)
				perm := rng.Perm(len(live))[:nd]
				dels = make([]utreexo.Hash, nd)
				for i, pi := range perm {
					dels[i] = live[pi]
				}
			}

			prevRoots := full.GetRoots()
			pr, err := full.Prove(dels)
			require.NoError(t, err)

			liveBefore := append([]utreexo.Hash(nil), live...)
			require.NoError(t, csn.Modify(adds, dels, pr))
			require.NoError(t, full.Modify(adds, dels, pr))
			require.NoError(t, ref.Modify(adds, dels, pr))

			if len(dels) > 0 {
				delSet := make(map[utreexo.Hash]struct{}, len(dels))
				for _, h := range dels {
					delSet[h] = struct{}{}
					delete(cached, h)
				}
				kept := live[:0]
				for _, h := range live {
					if _, gone := delSet[h]; !gone {
						kept = append(kept, h)
					}
				}
				live = kept
			}
			for _, a := range adds {
				live = append(live, a.Hash)
				if a.Remember {
					cached[a.Hash] = struct{}{}
				}
			}

			history = append(history, blockUndoRecord{
				prevRoots:  prevRoots,
				adds:       adds,
				addHashes:  addHashes,
				delHashes:  dels,
				proof:      pr,
				liveBefore: liveBefore,
			})

			// Random ingest.
			if len(live) > 0 && rng.Intn(2) == 0 {
				h := live[rng.Intn(len(live))]
				prH, err := full.Prove([]utreexo.Hash{h})
				require.NoError(t, err)
				require.NoError(t, csn.Verify([]utreexo.Hash{h}, prH, true))
				cached[h] = struct{}{}
			}

			// Random prune.
			if len(cached) > 0 && rng.Intn(3) == 0 {
				for h := range cached {
					require.NoError(t, csn.Prune([]utreexo.Hash{h}))
					delete(cached, h)
					break
				}
			}

			require.NoError(t, csn.sanityCheck())
			require.NoError(t, full.sanityCheck())
			require.Equal(t, ref.GetRoots(), csn.GetRoots())
			require.Equal(t, ref.GetRoots(), full.GetRoots())

			if len(cached) > 0 {
				allC := make([]utreexo.Hash, 0, len(cached))
				for h := range cached {
					allC = append(allC, h)
				}
				gotP, err := csn.Prove(allC)
				require.NoError(t, err)
				wantP, err := ref.Prove(allC)
				require.NoError(t, err)
				require.Equal(t, wantP, gotP)
			}

			// Periodic undo + re-apply.
			if len(history) > 0 && rng.Intn(5) == 0 {
				uDepth := 1 + rng.Intn(min(len(history), 4))
				undone := make([]blockUndoRecord, uDepth)
				for u := 0; u < uDepth; u++ {
					rec := history[len(history)-1]
					history = history[:len(history)-1]
					undone[uDepth-1-u] = rec

					require.NoError(t, csn.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
					require.NoError(t, full.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))
					require.NoError(t, ref.Undo(rec.addHashes, rec.proof, rec.delHashes, rec.prevRoots))

					for _, ah := range rec.addHashes {
						delete(cached, ah)
					}
					live = append([]utreexo.Hash(nil), rec.liveBefore...)

					require.NoError(t, csn.sanityCheck())
					require.NoError(t, full.sanityCheck())
					require.Equal(t, rec.prevRoots, csn.GetRoots())
					require.Equal(t, rec.prevRoots, full.GetRoots())
				}

				for _, rec := range undone {
					require.NoError(t, csn.Modify(rec.adds, rec.delHashes, rec.proof))
					require.NoError(t, full.Modify(rec.adds, rec.delHashes, rec.proof))
					require.NoError(t, ref.Modify(rec.adds, rec.delHashes, rec.proof))
					if len(rec.delHashes) > 0 {
						delSet := make(map[utreexo.Hash]struct{}, len(rec.delHashes))
						for _, h := range rec.delHashes {
							delSet[h] = struct{}{}
							delete(cached, h)
						}
						kept := live[:0]
						for _, h := range live {
							if _, gone := delSet[h]; !gone {
								kept = append(kept, h)
							}
						}
						live = kept
					}
					for _, a := range rec.adds {
						live = append(live, a.Hash)
						if a.Remember {
							cached[a.Hash] = struct{}{}
						}
					}
					history = append(history, rec)
					require.NoError(t, csn.sanityCheck())
					require.Equal(t, ref.GetRoots(), csn.GetRoots())
				}
			}
		}
	})
}
