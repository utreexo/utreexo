package pollard

import (
	"fmt"
	"math"

	"github.com/utreexo/utreexo"
)

// nodeIdx is a compact 32-bit handle into the slab arena.
// Value 0 (noNode) is the nil sentinel.
type nodeIdx uint32

const (
	noNode    nodeIdx = 0
	slabShift         = 10
	slabSize          = 1 << slabShift // 1024 nodes = 48 KiB per slab
	slabMask          = slabSize - 1
)

const (
	flagRemember uint32 = 1 << 0
	flagFree     uint32 = 1 << 1
)

// node is a single node in the sparse binary Merkle tree.
// Size is exactly 48 bytes with zero Go pointers (noscan for GC).
type node struct {
	hash   utreexo.Hash // 32 bytes
	parent nodeIdx      // 4 bytes (noNode for roots; next free slot when freed)
	left   nodeIdx      // 4 bytes (noNode for frontier/leaf nodes)
	right  nodeIdx      // 4 bytes (noNode iff left == noNode)
	flags  uint32       // 4 bytes
}

func (n *node) isRemembered() bool { return n.flags&flagRemember != 0 }

func (n *node) setRemember(v bool) {
	if v {
		n.flags |= flagRemember
	} else {
		n.flags &^= flagRemember
	}
}

func (n *node) isFree() bool    { return n.flags&flagFree != 0 }
func (n *node) isDeadEnd() bool { return n.left == noNode }
func (n *node) isRoot() bool    { return n.parent == noNode }

// arena manages fixed-size noscan slabs of 48-byte nodes with an O(1) intrusive
// free list. Slot 0 in slab 0 is permanently reserved as the noNode sentinel.
type arena struct {
	slabs     []*[slabSize]node
	nextIdx   nodeIdx
	freeHead  nodeIdx
	liveCount uint32
}

func (a *arena) init() {
	a.slabs = nil
	a.nextIdx = 1 // reserve 0 as noNode
	a.freeHead = noNode
	a.liveCount = 0
}

func (a *arena) ensureSlot(idx nodeIdx) {
	slabIdx := int(idx >> slabShift)
	for len(a.slabs) <= slabIdx {
		a.slabs = append(a.slabs, new([slabSize]node))
	}
}

func (a *arena) nodeAt(idx nodeIdx) *node {
	return &a.slabs[idx>>slabShift][idx&slabMask]
}

func (a *arena) alloc(h utreexo.Hash, remember bool) nodeIdx {
	var idx nodeIdx
	if a.freeHead != noNode {
		idx = a.freeHead
		n := a.nodeAt(idx)
		a.freeHead = n.parent
	} else {
		if a.nextIdx == math.MaxUint32 {
			panic("pollard: arena exhausted uint32 node index space")
		}
		if a.nextIdx == 0 {
			a.nextIdx = 1
		}
		idx = a.nextIdx
		a.nextIdx++
		a.ensureSlot(idx)
	}

	var flags uint32
	if remember {
		flags = flagRemember
	}
	*a.nodeAt(idx) = node{
		hash:  h,
		flags: flags,
	}
	a.liveCount++
	return idx
}

func (a *arena) free(idx nodeIdx) {
	if idx == noNode {
		return
	}
	n := a.nodeAt(idx)
	if n.isFree() {
		panic(fmt.Sprintf("pollard: double free of node %d", idx))
	}
	*n = node{
		parent: a.freeHead,
		flags:  flagFree,
	}
	a.freeHead = idx
	a.liveCount--
}

func (a *arena) capacity() uint32 {
	return uint32(len(a.slabs)) << slabShift
}

func (a *arena) shouldCompact() bool {
	capNodes := a.capacity()
	return capNodes > 4*slabSize && uint64(a.liveCount)*4 < uint64(capNodes)
}
