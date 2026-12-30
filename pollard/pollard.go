package pollard

import (
	"fmt"
	"math/bits"
	"slices"
	"sort"
	"sync"

	"github.com/utreexo/utreexo"
)

// Compile-time check that *Pollard satisfies utreexo.Utreexo.
var _ utreexo.Utreexo = (*Pollard)(nil)

// Pollard is a compact Utreexo accumulator backed by a sparse binary tree in a
// pointer-free slab arena. It always keeps the accumulator roots and caches any
// explicitly remembered leaves (along with the minimal set of sibling hashes
// required to prove them and update them efficiently across blocks and reorgs).
//
// All exported methods are safe for concurrent use.
type Pollard struct {
	mu sync.RWMutex

	arena arena

	// roots holds the root nodeIdx for each set bit in numLeaves, ordered from
	// highest row (MSB) to lowest row (LSB). Empty (deleted) roots are noNode.
	roots []nodeIdx

	// leafMap indexes only explicitly remembered leaves (flagRemember == true).
	leafMap map[utreexo.Hash]nodeIdx

	// numLeaves is the total number of leaves ever added to the accumulator.
	numLeaves uint64

	// full causes every added leaf and every undone deleted leaf to be
	// remembered automatically, and turns Prune/PruneAll into no-ops.
	full bool
}

// New creates an empty Pollard configured with opts.
func New(opts ...Option) *Pollard {
	var cfg config
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}

	p := &Pollard{
		leafMap: make(map[utreexo.Hash]nodeIdx, cfg.expectedNodes),
		full:    cfg.full,
	}
	p.arena.init()
	return p
}

// NewFromStump creates a roots-only Pollard initialized from s.
// Returns an error if len(s.Roots) does not match the number of set bits in s.NumLeaves.
func NewFromStump(s utreexo.Stump) (*Pollard, error) {
	wantRoots := bits.OnesCount64(s.NumLeaves)
	if len(s.Roots) != wantRoots {
		return nil, fmt.Errorf("stump root count mismatch: got %d roots for numLeaves=%d (want %d)",
			len(s.Roots), s.NumLeaves, wantRoots)
	}

	p := New()
	p.numLeaves = s.NumLeaves
	if wantRoots > 0 {
		p.roots = make([]nodeIdx, wantRoots)
		for i, h := range s.Roots {
			if h != emptyHash {
				p.roots[i] = p.arena.alloc(h, false)
			}
		}
	}
	return p, nil
}

// NewFromRoots creates a roots-only Pollard from roots and numLeaves.
func NewFromRoots(roots []utreexo.Hash, numLeaves uint64) (*Pollard, error) {
	return NewFromStump(utreexo.Stump{Roots: roots, NumLeaves: numLeaves})
}

// Clone returns an independent deep copy of the Pollard including all cached
// leaves and internal nodes.
func (p *Pollard) Clone() *Pollard {
	p.mu.RLock()
	defer p.mu.RUnlock()

	cp := &Pollard{
		roots:     make([]nodeIdx, len(p.roots)),
		leafMap:   make(map[utreexo.Hash]nodeIdx, len(p.leafMap)),
		numLeaves: p.numLeaves,
		full:      p.full,
	}
	cp.arena.init()
	for i, r := range p.roots {
		if r != noNode {
			cp.roots[i] = copySubtree(&p.arena, r, &cp.arena, cp.leafMap)
		}
	}
	return cp
}

// CopyWithRoots returns a roots-only copy of the Pollard (no cached leaves).
func (p *Pollard) CopyWithRoots() *Pollard {
	p.mu.RLock()
	defer p.mu.RUnlock()

	cp := &Pollard{
		roots:     make([]nodeIdx, len(p.roots)),
		leafMap:   make(map[utreexo.Hash]nodeIdx),
		numLeaves: p.numLeaves,
	}
	cp.arena.init()
	for i, r := range p.roots {
		if r != noNode {
			cp.roots[i] = cp.arena.alloc(p.arena.nodeAt(r).hash, false)
		}
	}
	return cp
}

// GetNumLeaves returns the total number of leaves ever added to the accumulator.
func (p *Pollard) GetNumLeaves() uint64 {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.numLeaves
}

// GetTreeRows returns TreeRows(numLeaves), matching utreexo.Utreexo.
func (p *Pollard) GetTreeRows() uint8 {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return utreexo.TreeRows(p.numLeaves)
}

// GetRoots returns the current root hashes ordered from highest row to lowest row.
func (p *Pollard) GetRoots() []utreexo.Hash {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.getRootsLocked()
}

func (p *Pollard) getRootsLocked() []utreexo.Hash {
	roots := make([]utreexo.Hash, len(p.roots))
	for i, r := range p.roots {
		if r != noNode {
			roots[i] = p.arena.nodeAt(r).hash
		}
	}
	return roots
}

// GetStump returns a Stump snapshot of the Pollard's current roots and numLeaves.
func (p *Pollard) GetStump() utreexo.Stump {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return utreexo.Stump{
		Roots:     p.getRootsLocked(),
		NumLeaves: p.numLeaves,
	}
}

// CachedLeaves returns the number of currently remembered leaves.
func (p *Pollard) CachedLeaves() int {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return len(p.leafMap)
}

// NodeCount returns the total number of live nodes currently stored in the arena
// (roots + internal nodes + proof siblings + remembered leaves).
func (p *Pollard) NodeCount() int {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return int(p.arena.liveCount)
}

// IsFull reports whether this Pollard operates in full mode (remembering all leaves).
func (p *Pollard) IsFull() bool {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.full
}

// GetHash returns the hash at the given canonical row-63 position, or an empty
// hash if the position does not exist or is not currently cached.
func (p *Pollard) GetHash(position uint64) utreexo.Hash {
	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.getHashLocked(position)
}

func (p *Pollard) getHashLocked(position uint64) utreexo.Hash {
	if p.numLeaves == 0 {
		return emptyHash
	}
	row := rowOf63(position)
	if row >= 64 {
		return emptyHash
	}
	maxRootRow := uint8(bits.Len64(p.numLeaves) - 1)
	if row > maxRootRow {
		return emptyHash
	}

	offset := position - startPositionAtRow63(row)
	validCount := p.numLeaves >> row
	if offset >= validCount {
		return emptyHash
	}

	branchLen := uint8(bits.Len64(offset^validCount) - 1)
	rootRow := row + branchLen
	rootIdx := rootIndexForRow(p.numLeaves, rootRow)
	cur := p.roots[rootIdx]
	if cur == noNode {
		return emptyHash
	}

	var pathBits uint64
	if branchLen > 0 {
		pathBits = offset & ((uint64(1) << branchLen) - 1)
	}
	for h := int(branchLen) - 1; h >= 0; h-- {
		n := p.arena.nodeAt(cur)
		if (pathBits>>uint(h))&1 == 0 {
			cur = n.left
		} else {
			cur = n.right
		}
		if cur == noNode {
			return emptyHash
		}
	}
	return p.arena.nodeAt(cur).hash
}

// GetLeafPosition returns the canonical row-63 position of a remembered leaf hash.
// Returns (0, false) if hash is not a currently remembered leaf.
func (p *Pollard) GetLeafPosition(hash utreexo.Hash) (uint64, bool) {
	if hash == emptyHash {
		return 0, false
	}
	p.mu.RLock()
	defer p.mu.RUnlock()

	idx, ok := p.leafMap[hash]
	if !ok {
		return 0, false
	}
	pos, ok := p.nodePositionLocked(idx)
	return pos, ok
}

// GetLeafPositions returns the row-63 positions and found flags for a batch of
// leaf hashes under a single read lock.
func (p *Pollard) GetLeafPositions(hashes []utreexo.Hash) ([]uint64, []bool) {
	p.mu.RLock()
	defer p.mu.RUnlock()

	positions := make([]uint64, len(hashes))
	found := make([]bool, len(hashes))
	for i, h := range hashes {
		if h == emptyHash {
			continue
		}
		idx, ok := p.leafMap[h]
		if !ok {
			continue
		}
		if pos, ok := p.nodePositionLocked(idx); ok {
			positions[i] = pos
			found[i] = true
		}
	}
	return positions, found
}

// nodePositionLocked computes the exact row-63 position of node idx by walking
// up parent pointers to its root.
func (p *Pollard) nodePositionLocked(idx nodeIdx) (uint64, bool) {
	var pathBits uint64
	var depth uint8
	cur := idx
	for {
		par := p.arena.nodeAt(cur).parent
		if par == noNode {
			break
		}
		if p.arena.nodeAt(par).right == cur {
			pathBits |= uint64(1) << depth
		}
		depth++
		cur = par
	}

	// Locate cur in p.roots scanning from LSB (lowest row) upward.
	rem := p.numLeaves
	rootIdx := len(p.roots) - 1
	for rem != 0 {
		rootRow := uint8(bits.TrailingZeros64(rem))
		if p.roots[rootIdx] == cur {
			anchor := rootPosition63(p.numLeaves, rootRow)
			return (anchor << depth) | pathBits, true
		}
		rem &= rem - 1
		rootIdx--
	}
	return 0, false
}

// Prove generates a canonical BIP-0181 inclusion proof for delHashes.
// All requested hashes must be currently remembered leaves in the Pollard.
// Proof.Targets preserves the caller's delHashes order in row-63 coordinates,
// and Proof.Proof is ordered in strictly ascending row-63 position order.
func (p *Pollard) Prove(delHashes []utreexo.Hash) (utreexo.Proof, error) {
	p.mu.RLock()
	defer p.mu.RUnlock()

	if len(delHashes) == 0 {
		return utreexo.Proof{}, nil
	}
	if p.numLeaves == 0 {
		return utreexo.Proof{}, fmt.Errorf("prove error: cannot prove %d hashes in empty pollard", len(delHashes))
	}

	// Zero-map, zero-sort fast path for single-leaf proofs: walking up from a
	// single node encounters siblings in strictly ascending row-63 order.
	if len(delHashes) == 1 {
		u, ok := p.leafMap[delHashes[0]]
		if !ok {
			return utreexo.Proof{}, fmt.Errorf("prove error: hash %s not cached", delHashes[0])
		}
		pos, ok := p.nodePositionLocked(u)
		if !ok {
			return utreexo.Proof{}, fmt.Errorf("prove error: root not found for hash %s", delHashes[0])
		}

		var proofHashes []utreexo.Hash
		cur := u
		for {
			par := p.arena.nodeAt(cur).parent
			if par == noNode {
				break
			}
			pn := p.arena.nodeAt(par)
			sib := pn.left
			if sib == cur {
				sib = pn.right
			}
			proofHashes = append(proofHashes, p.arena.nodeAt(sib).hash)
			cur = par
		}
		return utreexo.Proof{
			Targets: []uint64{pos},
			Proof:   proofHashes,
		}, nil
	}

	targets := make([]uint64, len(delHashes))
	targetNodes := make([]nodeIdx, len(delHashes))
	for i, h := range delHashes {
		u, ok := p.leafMap[h]
		if !ok {
			return utreexo.Proof{}, fmt.Errorf("prove error: hash %s not cached", h)
		}
		pos, ok := p.nodePositionLocked(u)
		if !ok {
			return utreexo.Proof{}, fmt.Errorf("prove error: root not found for hash %s", h)
		}
		targets[i] = pos
		targetNodes[i] = u
	}

	type visitedNode struct {
		idx nodeIdx
		pos uint64
	}
	computable := make(map[nodeIdx]struct{}, len(delHashes)*4)
	visited := make([]visitedNode, 0, len(delHashes)*4)

	for i, u := range targetNodes {
		cur := u
		pos := targets[i]
		for cur != noNode {
			if _, seen := computable[cur]; seen {
				break
			}
			computable[cur] = struct{}{}
			visited = append(visited, visitedNode{idx: cur, pos: pos})
			cur = p.arena.nodeAt(cur).parent
			pos = parent63(pos)
		}
	}

	type proofFrag struct {
		pos  uint64
		hash utreexo.Hash
	}
	frags := make([]proofFrag, 0, len(visited))
	for _, v := range visited {
		par := p.arena.nodeAt(v.idx).parent
		if par == noNode {
			continue
		}
		pn := p.arena.nodeAt(par)
		sib := pn.left
		if sib == v.idx {
			sib = pn.right
		}
		if _, isComp := computable[sib]; !isComp {
			frags = append(frags, proofFrag{
				pos:  v.pos ^ 1,
				hash: p.arena.nodeAt(sib).hash,
			})
		}
	}

	if len(frags) == 0 {
		return utreexo.Proof{Targets: targets}, nil
	}

	sort.Slice(frags, func(i, j int) bool {
		return frags[i].pos < frags[j].pos
	})

	proofHashes := make([]utreexo.Hash, len(frags))
	for i, f := range frags {
		proofHashes[i] = f.hash
	}
	return utreexo.Proof{
		Targets: targets,
		Proof:   proofHashes,
	}, nil
}

// Verify cryptographically verifies delHashes and proof against the Pollard's
// current roots. If remember is true and verification succeeds, the proof and
// delHashes are cached into the Pollard. On verification failure, the Pollard
// is left unmodified.
func (p *Pollard) Verify(delHashes []utreexo.Hash, proof utreexo.Proof, remember bool) error {
	if remember {
		p.mu.Lock()
		defer p.mu.Unlock()
		return p.verifyLocked(delHashes, proof, true)
	}

	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.verifyLocked(delHashes, proof, false)
}

// Ingest verifies and caches delHashes and proof into the Pollard.
// Equivalent to Verify(delHashes, proof, true).
func (p *Pollard) Ingest(delHashes []utreexo.Hash, proof utreexo.Proof) error {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.verifyLocked(delHashes, proof, true)
}

func (p *Pollard) verifyLocked(delHashes []utreexo.Hash, proof utreexo.Proof, remember bool) error {
	plan, err := buildProofPlan(p.numLeaves, proof.Targets, delHashes, proof.Proof, true, false)
	if err != nil {
		return err
	}
	if len(plan.roots) == 0 {
		return nil
	}

	for _, pr := range plan.roots {
		rootNode := p.roots[pr.rootIdx]
		wantHash := plan.nodes[pr.planIdx].beforeHash
		if rootNode == noNode || p.arena.nodeAt(rootNode).hash != wantHash {
			return fmt.Errorf("verify error: root %d hash mismatch", pr.rootIdx)
		}
	}

	if !remember {
		return nil
	}

	// Pre-validate against any existing cached subtrees before mutating.
	for _, pr := range plan.roots {
		if err := p.checkIngestLocked(p.roots[pr.rootIdx], &plan, pr.planIdx); err != nil {
			return err
		}
	}
	for _, pr := range plan.roots {
		p.ingestPlanNodeLocked(p.roots[pr.rootIdx], &plan, pr.planIdx)
	}
	return nil
}

func (p *Pollard) checkIngestLocked(u nodeIdx, plan *proofPlan, pIdx int32) error {
	pn := &plan.nodes[pIdx]
	un := p.arena.nodeAt(u)
	if un.hash != pn.beforeHash {
		return fmt.Errorf("ingest error: hash mismatch at pos %d", pn.pos)
	}
	if pn.isTarget() {
		if un.isDeadEnd() && !un.isRemembered() {
			if existing, dup := p.leafMap[un.hash]; dup && existing != u {
				return fmt.Errorf("ingest error: duplicate remembered leaf hash %s", un.hash)
			}
		}
		return nil
	}

	if un.isDeadEnd() {
		if un.isRemembered() {
			return fmt.Errorf("ingest error: cannot descend below remembered leaf at pos %d", pn.pos)
		}
		// Nothing cached below u; check only that targets under u don't collide
		// with existing remembered hashes elsewhere in leafMap.
		return p.checkIngestTargetsLocked(plan, pIdx)
	}

	var lHash, rHash utreexo.Hash
	if pn.leftIdx != noPlanIdx {
		lHash = plan.nodes[pn.leftIdx].beforeHash
	} else {
		lHash = pn.sibHash
	}
	if pn.rightIdx != noPlanIdx {
		rHash = plan.nodes[pn.rightIdx].beforeHash
	} else {
		rHash = pn.sibHash
	}
	if p.arena.nodeAt(un.left).hash != lHash || p.arena.nodeAt(un.right).hash != rHash {
		return fmt.Errorf("ingest error: child hash mismatch at pos %d", pn.pos)
	}
	if pn.leftIdx != noPlanIdx {
		if err := p.checkIngestLocked(un.left, plan, pn.leftIdx); err != nil {
			return err
		}
	}
	if pn.rightIdx != noPlanIdx {
		if err := p.checkIngestLocked(un.right, plan, pn.rightIdx); err != nil {
			return err
		}
	}
	return nil
}

func (p *Pollard) checkIngestTargetsLocked(plan *proofPlan, pIdx int32) error {
	pn := &plan.nodes[pIdx]
	if pn.isTarget() {
		if _, dup := p.leafMap[pn.beforeHash]; dup {
			return fmt.Errorf("ingest error: duplicate remembered leaf hash %s", pn.beforeHash)
		}
		return nil
	}
	if pn.leftIdx != noPlanIdx {
		if err := p.checkIngestTargetsLocked(plan, pn.leftIdx); err != nil {
			return err
		}
	}
	if pn.rightIdx != noPlanIdx {
		if err := p.checkIngestTargetsLocked(plan, pn.rightIdx); err != nil {
			return err
		}
	}
	return nil
}

func (p *Pollard) ingestPlanNodeLocked(u nodeIdx, plan *proofPlan, pIdx int32) {
	pn := &plan.nodes[pIdx]
	un := p.arena.nodeAt(u)
	if pn.isTarget() {
		if un.isDeadEnd() && !un.isRemembered() {
			un.setRemember(true)
			p.leafMap[un.hash] = u
		}
		return
	}

	var lHash, rHash utreexo.Hash
	if pn.leftIdx != noPlanIdx {
		lHash = plan.nodes[pn.leftIdx].beforeHash
	} else {
		lHash = pn.sibHash
	}
	if pn.rightIdx != noPlanIdx {
		rHash = plan.nodes[pn.rightIdx].beforeHash
	} else {
		rHash = pn.sibHash
	}

	if un.isDeadEnd() {
		l := p.arena.alloc(lHash, false)
		r := p.arena.alloc(rHash, false)
		un = p.arena.nodeAt(u)
		un.left = l
		un.right = r
		p.arena.nodeAt(l).parent = u
		p.arena.nodeAt(r).parent = u
	}

	if pn.leftIdx != noPlanIdx {
		p.ingestPlanNodeLocked(p.arena.nodeAt(u).left, plan, pn.leftIdx)
	}
	if pn.rightIdx != noPlanIdx {
		p.ingestPlanNodeLocked(p.arena.nodeAt(u).right, plan, pn.rightIdx)
	}
}

// Modify deletes delHashes (located by proof) and then adds adds to the Pollard.
// Cached leaves that are not deleted remain cached with their updated proof paths,
// and unneeded subtrees are pruned automatically.
//
// NOTE: Consistent with utreexo.Utreexo, Modify does not perform full root
// verification of proof (callers should call Verify first if untrusted), though
// structural/position/duplicate errors are rejected atomically before mutation.
func (p *Pollard) Modify(adds []utreexo.Leaf, delHashes []utreexo.Hash, proof utreexo.Proof) error {
	p.mu.Lock()
	defer p.mu.Unlock()

	if len(delHashes) != len(proof.Targets) {
		return fmt.Errorf("modify error: got %d targets but %d delHashes",
			len(proof.Targets), len(delHashes))
	}

	var plan proofPlan
	var err error
	if len(delHashes) > 0 {
		plan, err = buildProofPlan(p.numLeaves, proof.Targets, delHashes, proof.Proof, false, true)
		if err != nil {
			return err
		}
		for _, pr := range plan.roots {
			if p.roots[pr.rootIdx] == noNode {
				return fmt.Errorf("modify error: cannot delete from empty root %d", pr.rootIdx)
			}
			if err := p.checkDelPlanLocked(p.roots[pr.rootIdx], &plan, pr.planIdx); err != nil {
				return err
			}
		}
	}

	// Pre-validate that no newly remembered add collides with a surviving
	// remembered leaf or another remembered add in this batch.
	if err := p.checkAddsLocked(adds, delHashes); err != nil {
		return err
	}

	// Phase 1: Apply deletions.
	for _, pr := range plan.roots {
		newRoot := p.applyDelPlanLocked(p.roots[pr.rootIdx], &plan, pr.planIdx)
		p.roots[pr.rootIdx] = newRoot
		if newRoot != noNode {
			p.arena.nodeAt(newRoot).parent = noNode
		}
	}

	// Phase 2: Apply additions.
	p.addLocked(adds)

	p.maybeCompactLocked()
	return nil
}

func (p *Pollard) checkDelPlanLocked(u nodeIdx, plan *proofPlan, pIdx int32) error {
	pn := &plan.nodes[pIdx]
	un := p.arena.nodeAt(u)
	if pn.isTarget() {
		if !un.isDeadEnd() {
			return fmt.Errorf("modify error: target at pos %d is an internal node in pollard", pn.pos)
		}
		if pn.beforeHash != emptyHash && un.hash != pn.beforeHash {
			return fmt.Errorf("modify error: cached target hash mismatch at pos %d", pn.pos)
		}
		return nil
	}
	if un.isDeadEnd() {
		if un.isRemembered() {
			return fmt.Errorf("modify error: proof descends below remembered leaf at pos %d", pn.pos)
		}
		return nil
	}
	if pn.leftIdx != noPlanIdx {
		if err := p.checkDelPlanLocked(un.left, plan, pn.leftIdx); err != nil {
			return err
		}
	}
	if pn.rightIdx != noPlanIdx {
		if err := p.checkDelPlanLocked(un.right, plan, pn.rightIdx); err != nil {
			return err
		}
	}
	return nil
}

func (p *Pollard) checkAddsLocked(adds []utreexo.Leaf, delHashes []utreexo.Hash) error {
	if len(adds) == 0 {
		return nil
	}
	var delSet map[utreexo.Hash]struct{}
	var seenAdds map[utreexo.Hash]struct{}
	for _, add := range adds {
		if add.Hash == emptyHash || (!add.Remember && !p.full) {
			continue
		}
		if _, exists := p.leafMap[add.Hash]; exists {
			if len(delHashes) > 0 && delSet == nil {
				delSet = make(map[utreexo.Hash]struct{}, len(delHashes))
				for _, dh := range delHashes {
					delSet[dh] = struct{}{}
				}
			}
			if _, deleted := delSet[add.Hash]; !deleted {
				return fmt.Errorf("modify error: duplicate remembered leaf hash %s", add.Hash)
			}
		}
		if seenAdds == nil {
			seenAdds = make(map[utreexo.Hash]struct{}, len(adds))
		}
		if _, dup := seenAdds[add.Hash]; dup {
			return fmt.Errorf("modify error: duplicate remembered leaf hash %s in adds", add.Hash)
		}
		seenAdds[add.Hash] = struct{}{}
	}
	return nil
}

func (p *Pollard) applyDelPlanLocked(u nodeIdx, plan *proofPlan, pIdx int32) nodeIdx {
	pn := &plan.nodes[pIdx]

	// Entire subtree at pn.pos was deleted.
	if pn.afterHash == emptyHash {
		p.freeSubtreeLocked(u)
		return noNode
	}

	un := p.arena.nodeAt(u)
	if un.isDeadEnd() {
		un.hash = pn.afterHash
		return u
	}

	newL := un.left
	newR := un.right
	if pn.leftIdx != noPlanIdx {
		newL = p.applyDelPlanLocked(newL, plan, pn.leftIdx)
	}
	if pn.rightIdx != noPlanIdx {
		newR = p.applyDelPlanLocked(newR, plan, pn.rightIdx)
	}

	// If one child subtree was completely deleted, promote the surviving sibling.
	if newL == noNode {
		p.arena.free(u)
		return newR
	}
	if newR == noNode {
		p.arena.free(u)
		return newL
	}

	// Both children survived: update hash and prune if both are unremembered dead-ends.
	un = p.arena.nodeAt(u)
	un.left = newL
	un.right = newR
	un.hash = pn.afterHash
	ln := p.arena.nodeAt(newL)
	rn := p.arena.nodeAt(newR)
	ln.parent = u
	rn.parent = u
	if !ln.isRemembered() && !rn.isRemembered() && ln.isDeadEnd() && rn.isDeadEnd() {
		un.left = noNode
		un.right = noNode
		p.arena.free(newL)
		p.arena.free(newR)
	}
	return u
}

func (p *Pollard) addLocked(adds []utreexo.Leaf) {
	for _, add := range adds {
		rem := (add.Remember || p.full) && add.Hash != emptyHash
		curHash := add.Hash
		curNode := noNode
		if rem {
			curNode = p.arena.alloc(curHash, true)
			p.leafMap[curHash] = curNode
		}

		for h := uint8(0); (p.numLeaves>>h)&1 == 1; h++ {
			leftRoot := p.roots[len(p.roots)-1]
			p.roots = p.roots[:len(p.roots)-1]

			if leftRoot == noNode {
				// Empty (zombie) left root: cur moves up unchanged.
				continue
			}
			if curHash == emptyHash {
				// Adding an empty leaf: leftRoot moves up unchanged.
				curNode = leftRoot
				curHash = p.arena.nodeAt(leftRoot).hash
				continue
			}

			ln := p.arena.nodeAt(leftRoot)
			parentH := utreexo.ParentHash(ln.hash, curHash)

			curPrunable := curNode == noNode
			if !curPrunable {
				cn := p.arena.nodeAt(curNode)
				curPrunable = !cn.isRemembered() && cn.isDeadEnd()
			}
			if curPrunable && !ln.isRemembered() && ln.isDeadEnd() {
				// Both children are unremembered dead-ends: prune immediately.
				p.arena.free(leftRoot)
				if curNode != noNode {
					p.arena.free(curNode)
					curNode = noNode
				}
				curHash = parentH
				continue
			}

			if curNode == noNode {
				curNode = p.arena.alloc(curHash, false)
			}
			par := p.arena.alloc(parentH, false)
			pn := p.arena.nodeAt(par)
			pn.left = leftRoot
			pn.right = curNode
			p.arena.nodeAt(leftRoot).parent = par
			p.arena.nodeAt(curNode).parent = par
			curNode = par
			curHash = parentH
		}

		if curHash != emptyHash && curNode == noNode {
			curNode = p.arena.alloc(curHash, false)
		}
		if curNode != noNode {
			p.arena.nodeAt(curNode).parent = noNode
		}
		p.roots = append(p.roots, curNode)
		p.numLeaves++
	}
}

// Prune uncaches the specified leaf hashes and frees any internal/sibling nodes
// no longer required by remaining cached leaves. In full mode, Prune is a no-op.
func (p *Pollard) Prune(hashes []utreexo.Hash) error {
	p.mu.Lock()
	defer p.mu.Unlock()

	if p.full || len(hashes) == 0 {
		return nil
	}

	for _, h := range hashes {
		u, ok := p.leafMap[h]
		if !ok {
			continue
		}
		delete(p.leafMap, h)
		p.arena.nodeAt(u).setRemember(false)

		cur := u
		for {
			par := p.arena.nodeAt(cur).parent
			if par == noNode {
				break
			}
			pn := p.arena.nodeAt(par)
			l, r := pn.left, pn.right
			ln, rn := p.arena.nodeAt(l), p.arena.nodeAt(r)
			if !ln.isRemembered() && !rn.isRemembered() && ln.isDeadEnd() && rn.isDeadEnd() {
				pn.left = noNode
				pn.right = noNode
				p.arena.free(l)
				p.arena.free(r)
				cur = par
			} else {
				break
			}
		}
	}

	p.maybeCompactLocked()
	return nil
}

// PruneAll discards all cached leaves and internal nodes, keeping only the roots.
// In full mode, PruneAll is a no-op.
func (p *Pollard) PruneAll() {
	p.mu.Lock()
	defer p.mu.Unlock()

	if p.full {
		return
	}

	rootHashes := p.getRootsLocked()
	p.arena.init()
	clear(p.leafMap)
	p.roots = make([]nodeIdx, len(rootHashes))
	for i, h := range rootHashes {
		if h != emptyHash {
			p.roots[i] = p.arena.alloc(h, false)
		}
	}
}

type addMergeStep struct {
	leftHash      utreexo.Hash
	rightWasEmpty bool
}

// Undo reverts the most recent Modify call.
//
// All surviving cached leaves remain cached with their pre-block positions and
// proof paths restored, while any cached leaves from prevAdds are evicted.
// In full mode, deleted leaves (delHashes) are also resurrected as remembered.
// In non-full mode, delHashes are not newly added to the cache (use
// UndoAndRemember or Ingest if you also want delHashes cached).
//
// Undo validates prevAdds, proof, delHashes, and prevRoots against the current
// roots before mutating any state, so failed calls are atomic.
func (p *Pollard) Undo(prevAdds []utreexo.Hash, proof utreexo.Proof, delHashes, prevRoots []utreexo.Hash) error {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.undoLocked(prevAdds, proof, delHashes, prevRoots, p.full)
}

// UndoAndRemember behaves like Undo and additionally caches all resurrected
// delHashes as remembered leaves (useful when re-inserting disconnected block
// transactions back into a CSN mempool).
func (p *Pollard) UndoAndRemember(prevAdds []utreexo.Hash, proof utreexo.Proof, delHashes, prevRoots []utreexo.Hash) error {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.undoLocked(prevAdds, proof, delHashes, prevRoots, true)
}

func (p *Pollard) undoLocked(
	prevAdds []utreexo.Hash,
	proof utreexo.Proof,
	delHashes []utreexo.Hash,
	prevRoots []utreexo.Hash,
	rememberDels bool,
) error {
	if uint64(len(prevAdds)) > p.numLeaves {
		return fmt.Errorf("undo error: prevAdds length %d exceeds numLeaves %d",
			len(prevAdds), p.numLeaves)
	}
	if len(delHashes) != len(proof.Targets) {
		return fmt.Errorf("undo error: got %d targets but %d delHashes",
			len(proof.Targets), len(delHashes))
	}

	prevNumLeaves := p.numLeaves - uint64(len(prevAdds))
	wantPrevRoots := bits.OnesCount64(prevNumLeaves)
	if len(prevRoots) != wantPrevRoots {
		return fmt.Errorf("undo error: prevRoots count %d does not match expected %d for prevNumLeaves=%d",
			len(prevRoots), wantPrevRoots, prevNumLeaves)
	}

	// Build unified before/after plan for the deletions at prevNumLeaves.
	plan, err := buildProofPlan(prevNumLeaves, proof.Targets, delHashes, proof.Proof, true, true)
	if err != nil {
		return fmt.Errorf("undo error: %w", err)
	}

	// Verify proof against prevRoots and compute midRoots (state after dels, before adds).
	midRoots := make([]utreexo.Hash, len(prevRoots))
	copy(midRoots, prevRoots)
	for _, pr := range plan.roots {
		pn := &plan.nodes[pr.planIdx]
		if prevRoots[pr.rootIdx] == emptyHash || prevRoots[pr.rootIdx] != pn.beforeHash {
			return fmt.Errorf("undo error: proof root %d does not match prevRoots", pr.rootIdx)
		}
		midRoots[pr.rootIdx] = pn.afterHash
	}

	// Simulate adding prevAdds on top of midRoots in O(|prevAdds|) space/time,
	// recording each merge step for exact reversal.
	simRoots := make([]utreexo.Hash, len(midRoots), len(midRoots)+64)
	copy(simRoots, midRoots)
	addSteps := make([]addMergeStep, 0, len(prevAdds)+64)
	simLeaves := prevNumLeaves
	for _, addH := range prevAdds {
		curH := addH
		for h := uint8(0); (simLeaves>>h)&1 == 1; h++ {
			leftH := simRoots[len(simRoots)-1]
			simRoots = simRoots[:len(simRoots)-1]
			addSteps = append(addSteps, addMergeStep{
				leftHash:      leftH,
				rightWasEmpty: curH == emptyHash,
			})
			curH = utreexo.ParentHash(leftH, curH)
		}
		simRoots = append(simRoots, curH)
		simLeaves++
	}

	// Verify simulated final roots match current roots before mutating anything.
	curRoots := p.getRootsLocked()
	if !slices.Equal(simRoots, curRoots) {
		return fmt.Errorf("undo error: prevRoots + proof + prevAdds do not reproduce current roots")
	}

	// If remembering resurrected delHashes, verify none collide with surviving
	// remembered leaves that aren't in prevAdds.
	if rememberDels && len(delHashes) > 0 {
		var addSet map[utreexo.Hash]struct{}
		var seenDels map[utreexo.Hash]struct{}
		for _, dh := range delHashes {
			if seenDels == nil {
				seenDels = make(map[utreexo.Hash]struct{}, len(delHashes))
			}
			if _, dup := seenDels[dh]; dup {
				return fmt.Errorf("undo error: duplicate delHash %s", dh)
			}
			seenDels[dh] = struct{}{}

			if _, exists := p.leafMap[dh]; exists {
				if len(prevAdds) > 0 && addSet == nil {
					addSet = make(map[utreexo.Hash]struct{}, len(prevAdds))
					for _, ah := range prevAdds {
						addSet[ah] = struct{}{}
					}
				}
				if _, removedByUndoAdd := addSet[dh]; !removedByUndoAdd {
					return fmt.Errorf("undo error: resurrected delHash %s collides with surviving cached leaf", dh)
				}
			}
		}
	}

	// Phase 1: Reverse additions from last to first.
	stepCursor := len(addSteps)
	for i := len(prevAdds) - 1; i >= 0; i-- {
		p.numLeaves--
		merges := bits.TrailingZeros64(^p.numLeaves)

		curNode := p.roots[len(p.roots)-1]
		p.roots = p.roots[:len(p.roots)-1]

		base := stepCursor - merges
		for h := merges - 1; h >= 0; h-- {
			step := addSteps[base+h]
			if step.leftHash == emptyHash {
				// Left root was an empty (zombie) root; curNode moved up unchanged.
				p.roots = append(p.roots, noNode)
				continue
			}
			if step.rightWasEmpty {
				// Right side was empty; leftRoot moved up unchanged into curNode.
				if curNode != noNode {
					p.arena.nodeAt(curNode).parent = noNode
				}
				p.roots = append(p.roots, curNode)
				curNode = noNode
				continue
			}

			// Both left and right were non-empty.
			if curNode != noNode && !p.arena.nodeAt(curNode).isDeadEnd() {
				cn := p.arena.nodeAt(curNode)
				l, r := cn.left, cn.right
				p.arena.nodeAt(l).parent = noNode
				p.arena.nodeAt(r).parent = noNode
				p.arena.free(curNode)
				p.roots = append(p.roots, l)
				curNode = r
			} else {
				// Nothing cached below curNode; recreate dead-end left root.
				if curNode != noNode {
					p.arena.free(curNode)
					curNode = noNode
				}
				l := p.arena.alloc(step.leftHash, false)
				p.roots = append(p.roots, l)
			}
		}
		stepCursor = base

		if curNode != noNode {
			p.freeSubtreeLocked(curNode)
		}
	}

	// Phase 2: Reverse deletions, restoring surviving cached leaves in place.
	for _, pr := range plan.roots {
		newRoot := p.applyUndoDelPlanLocked(p.roots[pr.rootIdx], &plan, pr.planIdx, rememberDels)
		p.roots[pr.rootIdx] = newRoot
		if newRoot != noNode {
			p.arena.nodeAt(newRoot).parent = noNode
		}
	}

	p.maybeCompactLocked()
	return nil
}

// applyUndoDelPlanLocked is the exact structural inverse of applyDelPlanLocked.
// Given node u currently representing the surviving post-deletion subtree of
// pn.pos (with u == noNode iff pn.afterHash == emptyHash), it returns the node
// representing the pre-deletion subtree at pn.pos (with hash pn.beforeHash).
func (p *Pollard) applyUndoDelPlanLocked(
	u nodeIdx,
	plan *proofPlan,
	pIdx int32,
	rememberDels bool,
) nodeIdx {
	pn := &plan.nodes[pIdx]

	// Case 0: Deleted target leaf (u == noNode).
	if pn.isTarget() {
		n := p.arena.alloc(pn.beforeHash, rememberDels)
		if rememberDels {
			p.leafMap[pn.beforeHash] = n
		}
		return n
	}

	var leftBefore, leftAfter utreexo.Hash
	if pn.leftIdx != noPlanIdx {
		leftBefore = plan.nodes[pn.leftIdx].beforeHash
		leftAfter = plan.nodes[pn.leftIdx].afterHash
	} else {
		leftBefore = pn.sibHash
		leftAfter = pn.sibHash
	}

	var rightBefore, rightAfter utreexo.Hash
	if pn.rightIdx != noPlanIdx {
		rightBefore = plan.nodes[pn.rightIdx].beforeHash
		rightAfter = plan.nodes[pn.rightIdx].afterHash
	} else {
		rightBefore = pn.sibHash
		rightAfter = pn.sibHash
	}

	// Case 4: Entire subtree was deleted (both children became empty, u == noNode).
	if leftAfter == emptyHash && rightAfter == emptyHash {
		if !rememberDels {
			return p.arena.alloc(pn.beforeHash, false)
		}
		newL := p.applyUndoDelPlanLocked(noNode, plan, pn.leftIdx, true)
		newR := p.applyUndoDelPlanLocked(noNode, plan, pn.rightIdx, true)
		par := p.arena.alloc(pn.beforeHash, false)
		parNode := p.arena.nodeAt(par)
		parNode.left = newL
		parNode.right = newR
		p.arena.nodeAt(newL).parent = par
		p.arena.nodeAt(newR).parent = par
		return par
	}

	// Case 2: Left child was completely deleted, right child moved up into u.
	if leftAfter == emptyHash {
		un := p.arena.nodeAt(u)
		if !rememberDels && !un.isRemembered() && un.isDeadEnd() {
			un.hash = pn.beforeHash
			return u
		}
		newR := u
		if pn.rightIdx != noPlanIdx {
			newR = p.applyUndoDelPlanLocked(u, plan, pn.rightIdx, rememberDels)
		}
		var newL nodeIdx
		if rememberDels {
			newL = p.applyUndoDelPlanLocked(noNode, plan, pn.leftIdx, true)
		} else {
			newL = p.arena.alloc(leftBefore, false)
		}
		par := p.arena.alloc(pn.beforeHash, false)
		parNode := p.arena.nodeAt(par)
		parNode.left = newL
		parNode.right = newR
		p.arena.nodeAt(newL).parent = par
		p.arena.nodeAt(newR).parent = par
		return par
	}

	// Case 3: Right child was completely deleted, left child moved up into u.
	if rightAfter == emptyHash {
		un := p.arena.nodeAt(u)
		if !rememberDels && !un.isRemembered() && un.isDeadEnd() {
			un.hash = pn.beforeHash
			return u
		}
		newL := u
		if pn.leftIdx != noPlanIdx {
			newL = p.applyUndoDelPlanLocked(u, plan, pn.leftIdx, rememberDels)
		}
		var newR nodeIdx
		if rememberDels {
			newR = p.applyUndoDelPlanLocked(noNode, plan, pn.rightIdx, true)
		} else {
			newR = p.arena.alloc(rightBefore, false)
		}
		par := p.arena.alloc(pn.beforeHash, false)
		parNode := p.arena.nodeAt(par)
		parNode.left = newL
		parNode.right = newR
		p.arena.nodeAt(newL).parent = par
		p.arena.nodeAt(newR).parent = par
		return par
	}

	// Case 1: Both children survived.
	un := p.arena.nodeAt(u)
	if un.isDeadEnd() {
		if !rememberDels {
			un.hash = pn.beforeHash
			return u
		}
		var newL, newR nodeIdx
		if pn.leftIdx != noPlanIdx {
			newL = p.applyUndoDelPlanLocked(p.arena.alloc(leftAfter, false), plan, pn.leftIdx, true)
		} else {
			newL = p.arena.alloc(leftBefore, false)
		}
		if pn.rightIdx != noPlanIdx {
			newR = p.applyUndoDelPlanLocked(p.arena.alloc(rightAfter, false), plan, pn.rightIdx, true)
		} else {
			newR = p.arena.alloc(rightBefore, false)
		}
		un = p.arena.nodeAt(u)
		un.left = newL
		un.right = newR
		un.hash = pn.beforeHash
		p.arena.nodeAt(newL).parent = u
		p.arena.nodeAt(newR).parent = u
		return u
	}

	newL := un.left
	newR := un.right
	if pn.leftIdx != noPlanIdx {
		newL = p.applyUndoDelPlanLocked(newL, plan, pn.leftIdx, rememberDels)
	}
	if pn.rightIdx != noPlanIdx {
		newR = p.applyUndoDelPlanLocked(newR, plan, pn.rightIdx, rememberDels)
	}
	un = p.arena.nodeAt(u)
	un.left = newL
	un.right = newR
	un.hash = pn.beforeHash
	p.arena.nodeAt(newL).parent = u
	p.arena.nodeAt(newR).parent = u
	return u
}

// GetMissingPositions returns all canonical row-63 proof positions needed to
// verify targets that are not currently cached in the Pollard.
func (p *Pollard) GetMissingPositions(targets []uint64) []uint64 {
	if len(targets) == 0 {
		return []uint64{}
	}

	p.mu.RLock()
	defer p.mu.RUnlock()

	proofPos, err := proofPositions63(targets, p.numLeaves)
	if err != nil {
		return nil
	}

	missing := make([]uint64, 0, len(proofPos))
	for _, pos := range proofPos {
		if p.getHashLocked(pos) == emptyHash {
			missing = append(missing, pos)
		}
	}
	return missing
}

// VerifyPartialProof fills in any cached proof positions from the Pollard,
// merges them with proofHashes (which must supply the missing positions in
// strictly ascending row-63 order), and verifies delHashes at targets.
// If remember is true and verification succeeds, the proof and delHashes are cached.
func (p *Pollard) VerifyPartialProof(
	targets []uint64,
	delHashes []utreexo.Hash,
	proofHashes []utreexo.Hash,
	remember bool,
) error {
	if remember {
		p.mu.Lock()
		defer p.mu.Unlock()
	} else {
		p.mu.RLock()
		defer p.mu.RUnlock()
	}

	if len(targets) != len(delHashes) {
		return fmt.Errorf("verify partial proof error: got %d targets but %d delHashes",
			len(targets), len(delHashes))
	}
	if len(targets) == 0 {
		if len(proofHashes) != 0 {
			return fmt.Errorf("verify partial proof error: %d unused proof hashes", len(proofHashes))
		}
		return nil
	}

	proofPos, err := proofPositions63(targets, p.numLeaves)
	if err != nil {
		return err
	}

	fullHashes := make([]utreexo.Hash, len(proofPos))
	pIdx := 0
	for i, pos := range proofPos {
		h := p.getHashLocked(pos)
		if h != emptyHash {
			fullHashes[i] = h
			continue
		}
		if pIdx >= len(proofHashes) {
			return fmt.Errorf("verify partial proof error: proof too short (missing pos %d)", pos)
		}
		fullHashes[i] = proofHashes[pIdx]
		pIdx++
	}
	if pIdx != len(proofHashes) {
		return fmt.Errorf("verify partial proof error: %d unused partial proof hashes", len(proofHashes)-pIdx)
	}

	return p.verifyLocked(delHashes, utreexo.Proof{
		Targets: targets,
		Proof:   fullHashes,
	}, remember)
}

// MakeProofFull merges proofHashes (for positions where haves[i] is true) with
// hashes cached in the Pollard (where haves[i] is false) to return a full proof.
func (p *Pollard) MakeProofFull(
	targets []uint64,
	haves []bool,
	proofHashes []utreexo.Hash,
) (*utreexo.Proof, error) {
	p.mu.RLock()
	defer p.mu.RUnlock()

	haveCnt := 0
	for _, have := range haves {
		if have {
			haveCnt++
		}
	}
	if haveCnt != len(proofHashes) {
		return nil, fmt.Errorf("make proof full error: haves indicates %d hashes but got %d",
			haveCnt, len(proofHashes))
	}

	proofPos, err := proofPositions63(targets, p.numLeaves)
	if err != nil {
		return nil, err
	}
	if len(haves) != len(proofPos) {
		return nil, fmt.Errorf("make proof full error: haves length %d does not match required proof positions %d",
			len(haves), len(proofPos))
	}

	allProof := make([]utreexo.Hash, len(proofPos))
	pIdx := 0
	for i, pos := range proofPos {
		if haves[i] {
			allProof[i] = proofHashes[pIdx]
			pIdx++
			continue
		}
		h := p.getHashLocked(pos)
		if h == emptyHash {
			return nil, fmt.Errorf("make proof full error: missing cached hash for position %d", pos)
		}
		allProof[i] = h
	}

	targetsCopy := make([]uint64, len(targets))
	copy(targetsCopy, targets)
	return &utreexo.Proof{
		Targets: targetsCopy,
		Proof:   allProof,
	}, nil
}

// Compact rebuilds the slab arena densely in DFS pre-order and releases excess
// slabs back to the Go runtime.
func (p *Pollard) Compact() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.compactLocked()
}

func (p *Pollard) maybeCompactLocked() {
	if p.arena.shouldCompact() {
		p.compactLocked()
	}
}

func (p *Pollard) compactLocked() {
	var newArena arena
	newArena.init()
	newLeafMap := make(map[utreexo.Hash]nodeIdx, len(p.leafMap))
	for i, r := range p.roots {
		if r != noNode {
			p.roots[i] = copySubtree(&p.arena, r, &newArena, newLeafMap)
		}
	}
	p.arena = newArena
	p.leafMap = newLeafMap
}

func copySubtree(src *arena, u nodeIdx, dst *arena, dstLeafMap map[utreexo.Hash]nodeIdx) nodeIdx {
	sn := src.nodeAt(u)
	rem := sn.isRemembered()
	nu := dst.alloc(sn.hash, rem)
	if rem {
		dstLeafMap[sn.hash] = nu
	}
	if sn.left != noNode {
		nl := copySubtree(src, sn.left, dst, dstLeafMap)
		nr := copySubtree(src, sn.right, dst, dstLeafMap)
		dn := dst.nodeAt(nu)
		dn.left = nl
		dn.right = nr
		dst.nodeAt(nl).parent = nu
		dst.nodeAt(nr).parent = nu
	}
	return nu
}

func (p *Pollard) freeSubtreeLocked(u nodeIdx) {
	if u == noNode {
		return
	}
	un := p.arena.nodeAt(u)
	if un.isRemembered() {
		delete(p.leafMap, un.hash)
	}
	l, r := un.left, un.right
	p.arena.free(u)
	if l != noNode {
		p.freeSubtreeLocked(l)
		p.freeSubtreeLocked(r)
	}
}

// String returns a human-readable ASCII representation of the Pollard (or its
// roots when GetTreeRows() > 6), using utreexo.String.
func (p *Pollard) String() string {
	return utreexo.String(treeRowsView{p: p})
}

// AllSubTreesToString returns a string representation of each subtree in the
// Pollard using utreexo.AllSubTreesToString.
func (p *Pollard) AllSubTreesToString() string {
	return utreexo.AllSubTreesToString(treeRowsView{p: p})
}
