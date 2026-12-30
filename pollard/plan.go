package pollard

import (
	"fmt"
	"sort"

	"github.com/utreexo/utreexo"
)

const noPlanIdx int32 = -1

// planNode represents a single affected position along the paths from
// proof.Targets up to the affected roots.
//
// Invariants:
//   - Target leaf nodes have leftIdx == noPlanIdx && rightIdx == noPlanIdx.
//   - Internal nodes have at least one of leftIdx or rightIdx != noPlanIdx; if
//     one side is noPlanIdx, sibHash holds that untouched sibling's hash.
type planNode struct {
	beforeHash utreexo.Hash
	afterHash  utreexo.Hash
	sibHash    utreexo.Hash // valid for whichever of leftIdx/rightIdx == noPlanIdx on internal nodes
	pos        uint64
	leftIdx    int32 // index into proofPlan.nodes if left child is affected, else noPlanIdx
	rightIdx   int32 // index into proofPlan.nodes if right child is affected, else noPlanIdx
}

func (pn *planNode) isTarget() bool {
	return pn.leftIdx == noPlanIdx && pn.rightIdx == noPlanIdx
}

type planRoot struct {
	rootIdx uint8
	planIdx int32
}

// proofPlan is the flat arena representation of the Merkle paths touched by a
// batch of targets and proof hashes.
type proofPlan struct {
	nodes []planNode
	roots []planRoot
}

type targetInput struct {
	pos  uint64
	hash utreexo.Hash
}

// buildProofPlan validates targets and proofHashes against numLeaves and builds
// a bottom-up affected-node DAG in O(M) time (plus O(K log K) initial target sort).
//
// When computeBefore is true, delHashes must match len(targets) and every
// planNode.beforeHash is populated.
// When computeAfter is true, every planNode.afterHash is populated (emptyHash
// indicates that the entire subtree at that position was deleted).
func buildProofPlan(
	numLeaves uint64,
	targets []uint64,
	delHashes []utreexo.Hash,
	proofHashes []utreexo.Hash,
	computeBefore bool,
	computeAfter bool,
) (proofPlan, error) {
	if len(targets) == 0 {
		if len(delHashes) != 0 {
			return proofPlan{}, fmt.Errorf("invalid proof: got %d targets but %d hashes",
				len(targets), len(delHashes))
		}
		if len(proofHashes) != 0 {
			return proofPlan{}, fmt.Errorf("invalid proof: %d unused proof hashes for 0 targets",
				len(proofHashes))
		}
		return proofPlan{}, nil
	}
	if delHashes != nil && len(delHashes) != len(targets) {
		return proofPlan{}, fmt.Errorf("invalid proof: got %d targets but %d hashes",
			len(targets), len(delHashes))
	}
	if computeBefore && delHashes == nil {
		return proofPlan{}, fmt.Errorf("invalid proof: delHashes required to compute pre-deletion hashes")
	}
	if numLeaves == 0 {
		return proofPlan{}, fmt.Errorf("invalid proof: cannot prove %d targets in empty accumulator",
			len(targets))
	}

	k := len(targets)
	sorted := make([]targetInput, k)
	for i, pos := range targets {
		if !inForest63(pos, numLeaves) {
			return proofPlan{}, fmt.Errorf("invalid proof: target position %d does not exist in forest with %d leaves",
				pos, numLeaves)
		}
		var h utreexo.Hash
		if delHashes != nil {
			h = delHashes[i]
			if h == emptyHash {
				return proofPlan{}, fmt.Errorf("invalid proof: empty target hash at index %d", i)
			}
		}
		sorted[i] = targetInput{pos: pos, hash: h}
	}

	sort.Slice(sorted, func(i, j int) bool {
		return sorted[i].pos < sorted[j].pos
	})
	for i := 1; i < k; i++ {
		if sorted[i].pos == sorted[i-1].pos {
			return proofPlan{}, fmt.Errorf("invalid proof: duplicate target position %d", sorted[i].pos)
		}
	}

	// Pre-allocate nodes: k targets + estimated internal merges.
	nodes := make([]planNode, k, k*4)
	for i, ti := range sorted {
		nodes[i] = planNode{
			pos:        ti.pos,
			beforeHash: ti.hash,
			afterHash:  emptyHash,
			leftIdx:    noPlanIdx,
			rightIdx:   noPlanIdx,
		}
	}

	var roots []planRoot

	// Two-queue linear merge:
	// - target queue:   nodes[0 .. k-1], cursor tIdx
	// - computed queue: nodes[k .. len-1], cursor cIdx
	// Both queues remain in strictly ascending row-63 position order.
	tIdx := 0
	cIdx := k
	proofIdx := 0

	for tIdx < k || cIdx < len(nodes) {
		var idx1 int32
		if tIdx < k && cIdx < len(nodes) {
			tPos := nodes[tIdx].pos
			cPos := nodes[cIdx].pos
			if tPos == cPos {
				return proofPlan{}, fmt.Errorf("invalid proof: target position %d overlaps computed ancestor", tPos)
			}
			if tPos < cPos {
				idx1 = int32(tIdx)
				tIdx++
			} else {
				idx1 = int32(cIdx)
				cIdx++
			}
		} else if tIdx < k {
			idx1 = int32(tIdx)
			tIdx++
		} else {
			idx1 = int32(cIdx)
			cIdx++
		}

		pos1 := nodes[idx1].pos
		row1 := rowOf63(pos1)

		// Check if we reached a forest root.
		if (numLeaves>>row1)&1 == 1 && pos1 == rootPosition63(numLeaves, row1) {
			roots = append(roots, planRoot{
				rootIdx: rootIndexForRow(numLeaves, row1),
				planIdx: idx1,
			})
			continue
		}

		sibPos := pos1 ^ 1
		parentPos := parent63(pos1)

		// Check whether sibling is the next element in either queue.
		// Because we pop in strictly ascending order, only a left child (pos1&1 == 0)
		// can have its sibling (pos1+1) still waiting in either queue.
		idx2 := noPlanIdx
		if pos1&1 == 0 {
			tMatch := tIdx < k && nodes[tIdx].pos == sibPos
			cMatch := cIdx < len(nodes) && nodes[cIdx].pos == sibPos
			if tMatch && cMatch {
				return proofPlan{}, fmt.Errorf("invalid proof: overlapping sibling position %d", sibPos)
			}
			if tMatch {
				idx2 = int32(tIdx)
				tIdx++
			} else if cMatch {
				idx2 = int32(cIdx)
				cIdx++
			}
		}

		var pNode planNode
		pNode.pos = parentPos

		if idx2 != noPlanIdx {
			// Both children are affected nodes (pos1 is left, sibPos is right).
			pNode.leftIdx = idx1
			pNode.rightIdx = idx2
			if computeBefore {
				pNode.beforeHash = utreexo.ParentHash(nodes[idx1].beforeHash, nodes[idx2].beforeHash)
			}
			if computeAfter {
				pNode.afterHash = utreexo.ParentHash(nodes[idx1].afterHash, nodes[idx2].afterHash)
			}
		} else {
			// Sibling must come from proofHashes.
			if proofIdx >= len(proofHashes) {
				return proofPlan{}, fmt.Errorf("invalid proof: proof too short (need hash for position %d)", sibPos)
			}
			sibHash := proofHashes[proofIdx]
			proofIdx++
			if sibHash == emptyHash {
				return proofPlan{}, fmt.Errorf("invalid proof: empty proof hash for position %d", sibPos)
			}

			if pos1&1 == 0 {
				// pos1 is left child, sibHash is right child.
				pNode.leftIdx = idx1
				pNode.rightIdx = noPlanIdx
				pNode.sibHash = sibHash
				if computeBefore {
					pNode.beforeHash = utreexo.ParentHash(nodes[idx1].beforeHash, sibHash)
				}
				if computeAfter {
					pNode.afterHash = utreexo.ParentHash(nodes[idx1].afterHash, sibHash)
				}
			} else {
				// sibHash is left child, pos1 is right child.
				pNode.leftIdx = noPlanIdx
				pNode.rightIdx = idx1
				pNode.sibHash = sibHash
				if computeBefore {
					pNode.beforeHash = utreexo.ParentHash(sibHash, nodes[idx1].beforeHash)
				}
				if computeAfter {
					pNode.afterHash = utreexo.ParentHash(sibHash, nodes[idx1].afterHash)
				}
			}
		}

		nodes = append(nodes, pNode)
	}

	if proofIdx != len(proofHashes) {
		return proofPlan{}, fmt.Errorf("invalid proof: %d unused proof hashes (consumed %d of %d)",
			len(proofHashes)-proofIdx, proofIdx, len(proofHashes))
	}

	return proofPlan{
		nodes: nodes,
		roots: roots,
	}, nil
}
