package pollard

import (
	"fmt"
	"math/bits"
	"slices"

	"github.com/utreexo/utreexo"
)

// rowOf63 returns the row (0..63) of a row-63 position, or 64 if pos == ^uint64(0).
func rowOf63(pos uint64) uint8 {
	return uint8(bits.LeadingZeros64(^pos))
}

// startPositionAtRow63 returns the smallest position on row r in row-63 space.
func startPositionAtRow63(row uint8) uint64 {
	if row == 0 {
		return 0
	}
	return ^uint64(0) << (64 - row)
}

// rootPosition63 returns the row-63 position of the root at row h for numLeaves.
func rootPosition63(numLeaves uint64, row uint8) uint64 {
	if row == 0 {
		return numLeaves &^ 1
	}
	return (^uint64(0) << (64 - row)) | ((numLeaves >> row) &^ 1)
}

// parent63 returns the row-63 parent position of pos.
func parent63(pos uint64) uint64 {
	return (pos >> 1) | (uint64(1) << DefaultForestRows)
}

// inForest63 reports whether pos exists in an accumulator with numLeaves leaves.
func inForest63(pos, numLeaves uint64) bool {
	if numLeaves == 0 {
		return false
	}
	row := rowOf63(pos)
	if row >= 64 {
		return false
	}
	maxRootRow := uint8(bits.Len64(numLeaves) - 1)
	if row > maxRootRow {
		return false
	}
	offset := pos - startPositionAtRow63(row)
	return offset < (numLeaves >> row)
}

// isRoot63 reports whether pos is a root position in an accumulator with numLeaves leaves.
func isRoot63(pos, numLeaves uint64) bool {
	if numLeaves == 0 {
		return false
	}
	row := rowOf63(pos)
	if row >= 64 {
		return false
	}
	return (numLeaves>>row)&1 == 1 && pos == rootPosition63(numLeaves, row)
}

// rootIndexForRow returns the index in roots (ordered highest row to lowest row)
// for a root on row r. Caller must ensure (numLeaves>>r)&1 == 1.
func rootIndexForRow(numLeaves uint64, row uint8) uint8 {
	if row >= 63 {
		return 0
	}
	return uint8(bits.OnesCount64(numLeaves >> (row + 1)))
}

// proofPositions63 returns the canonical strictly-ascending row-63 proof sibling
// positions required to prove targets (in row-63 space) against numLeaves.
// Returns an error if any target is out of range, duplicated, or overlaps an
// ancestor/descendant of another target.
func proofPositions63(targets []uint64, numLeaves uint64) ([]uint64, error) {
	if len(targets) == 0 {
		return nil, nil
	}
	if numLeaves == 0 {
		return nil, fmt.Errorf("cannot compute proof positions in empty accumulator")
	}

	sorted := make([]uint64, len(targets))
	copy(sorted, targets)
	slices.Sort(sorted)

	for i, pos := range sorted {
		if !inForest63(pos, numLeaves) {
			return nil, fmt.Errorf("target position %d does not exist in forest with %d leaves",
				pos, numLeaves)
		}
		if i > 0 && sorted[i-1] == pos {
			return nil, fmt.Errorf("duplicate target position %d", pos)
		}
	}

	computed := make([]uint64, 0, len(sorted)*2)
	proofPos := make([]uint64, 0, len(sorted)*2)

	tIdx, cIdx := 0, 0
	for tIdx < len(sorted) || cIdx < len(computed) {
		var pos uint64
		if tIdx < len(sorted) && cIdx < len(computed) {
			if sorted[tIdx] == computed[cIdx] {
				return nil, fmt.Errorf("invalid targets: overlapping position %d", sorted[tIdx])
			}
			if sorted[tIdx] < computed[cIdx] {
				pos = sorted[tIdx]
				tIdx++
			} else {
				pos = computed[cIdx]
				cIdx++
			}
		} else if tIdx < len(sorted) {
			pos = sorted[tIdx]
			tIdx++
		} else {
			pos = computed[cIdx]
			cIdx++
		}

		if isRoot63(pos, numLeaves) {
			continue
		}

		sibPos := pos ^ 1
		hasSib := false
		if pos&1 == 0 {
			// Only a left child can have its sibling still ahead in the sorted queues.
			tMatch := tIdx < len(sorted) && sorted[tIdx] == sibPos
			cMatch := cIdx < len(computed) && computed[cIdx] == sibPos
			if tMatch && cMatch {
				return nil, fmt.Errorf("invalid targets: overlapping sibling position %d", sibPos)
			}
			if tMatch {
				tIdx++
				hasSib = true
			} else if cMatch {
				cIdx++
				hasSib = true
			}
		}

		if !hasSib {
			proofPos = append(proofPos, sibPos)
		}
		computed = append(computed, parent63(pos))
	}

	return proofPos, nil
}

// treeRowsView adapts a Pollard (whose public GetHash takes row-63 positions)
// to utreexo.ToString, whose String / AllSubTreesToString helpers pass positions
// in TreeRows(numLeaves) space.
type treeRowsView struct {
	p *Pollard
}

func (v treeRowsView) GetRoots() []utreexo.Hash { return v.p.GetRoots() }
func (v treeRowsView) GetNumLeaves() uint64     { return v.p.GetNumLeaves() }
func (v treeRowsView) GetTreeRows() uint8       { return v.p.GetTreeRows() }
func (v treeRowsView) GetHash(pos uint64) utreexo.Hash {
	v.p.mu.RLock()
	defer v.p.mu.RUnlock()
	treeRows := utreexo.TreeRows(v.p.numLeaves)
	if treeRows != DefaultForestRows {
		pos = utreexo.TranslatePos(pos, treeRows, DefaultForestRows)
	}
	return v.p.getHashLocked(pos)
}
