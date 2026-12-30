package pollard

import (
	"bufio"
	"encoding/binary"
	"fmt"
	"io"
	"math/bits"

	"github.com/utreexo/utreexo"
)

var serializeMagic = [4]byte{'U', 'P', 'O', 'L'}

const (
	serializeVersion byte = 1
	headerSize            = 4 + 1 + 1 + 8 // magic + version + flags + numLeaves

	serializeFlagFull byte = 1 << 0

	tagEmpty    byte = 0 // empty (zombie) root; 1 byte total
	tagDeadEnd  byte = 1 // unremembered frontier node; 1 + 32 bytes
	tagLeaf     byte = 2 // remembered leaf node; 1 + 32 bytes
	tagInternal byte = 3 // internal node (hash recomputed from children); 1 byte + left + right
)

type countingWriter struct {
	w io.Writer
	n int64
}

func (cw *countingWriter) Write(p []byte) (int, error) {
	n, err := cw.w.Write(p)
	cw.n += int64(n)
	return n, err
}

// SerializeSize returns the exact number of bytes WriteTo will write.
func (p *Pollard) SerializeSize() int {
	p.mu.RLock()
	defer p.mu.RUnlock()

	size := headerSize
	for _, r := range p.roots {
		size += p.subtreeSerializeSizeLocked(r)
	}
	return size
}

func (p *Pollard) subtreeSerializeSizeLocked(u nodeIdx) int {
	if u == noNode {
		return 1 // tagEmpty
	}
	un := p.arena.nodeAt(u)
	if un.isDeadEnd() {
		return 1 + 32 // tagDeadEnd or tagLeaf + 32-byte hash
	}
	return 1 + p.subtreeSerializeSizeLocked(un.left) + p.subtreeSerializeSizeLocked(un.right)
}

// WriteTo writes the Pollard in compact binary format. Internal node hashes are
// omitted and recomputed from their children during ReadFrom, cutting wire/disk
// size nearly in half while verifying Merkle integrity on load.
func (p *Pollard) WriteTo(w io.Writer) (int64, error) {
	p.mu.RLock()
	defer p.mu.RUnlock()

	cw := &countingWriter{w: w}
	bw := bufio.NewWriter(cw)

	var hdr [headerSize]byte
	copy(hdr[0:4], serializeMagic[:])
	hdr[4] = serializeVersion
	if p.full {
		hdr[5] |= serializeFlagFull
	}
	binary.LittleEndian.PutUint64(hdr[6:14], p.numLeaves)

	if _, err := bw.Write(hdr[:]); err != nil {
		_ = bw.Flush()
		return cw.n, err
	}

	for _, r := range p.roots {
		if err := p.writeSubtreeLocked(bw, r); err != nil {
			_ = bw.Flush()
			return cw.n, err
		}
	}

	err := bw.Flush()
	return cw.n, err
}

func (p *Pollard) writeSubtreeLocked(w *bufio.Writer, u nodeIdx) error {
	if u == noNode {
		return w.WriteByte(tagEmpty)
	}

	un := p.arena.nodeAt(u)
	if un.isDeadEnd() {
		tag := tagDeadEnd
		if un.isRemembered() {
			tag = tagLeaf
		}
		if err := w.WriteByte(tag); err != nil {
			return err
		}
		_, err := w.Write(un.hash[:])
		return err
	}

	if err := w.WriteByte(tagInternal); err != nil {
		return err
	}
	if err := p.writeSubtreeLocked(w, un.left); err != nil {
		return err
	}
	return p.writeSubtreeLocked(w, un.right)
}

// ReadFrom restores a Pollard from r without reading past the end of the
// serialized stream. On success it atomically replaces the receiver's state;
// on error the receiver is left unmodified.
func (p *Pollard) ReadFrom(r io.Reader) (int64, error) {
	var readBytes int64

	var hdr [headerSize]byte
	n, err := io.ReadFull(r, hdr[:])
	readBytes += int64(n)
	if err != nil {
		return readBytes, fmt.Errorf("read pollard header: %w", err)
	}
	if hdr[0] != serializeMagic[0] || hdr[1] != serializeMagic[1] ||
		hdr[2] != serializeMagic[2] || hdr[3] != serializeMagic[3] {
		return readBytes, fmt.Errorf("invalid pollard magic %x", hdr[0:4])
	}
	if hdr[4] != serializeVersion {
		return readBytes, fmt.Errorf("unsupported pollard version %d", hdr[4])
	}
	if hdr[5]&^serializeFlagFull != 0 {
		return readBytes, fmt.Errorf("unknown pollard flags 0x%02x", hdr[5])
	}

	full := hdr[5]&serializeFlagFull != 0
	numLeaves := binary.LittleEndian.Uint64(hdr[6:14])
	numRoots := bits.OnesCount64(numLeaves)

	tmp := &Pollard{
		roots:     make([]nodeIdx, numRoots),
		leafMap:   make(map[utreexo.Hash]nodeIdx),
		numLeaves: numLeaves,
		full:      full,
	}
	tmp.arena.init()

	// Collect root rows from highest to lowest so each subtree has an exact
	// maximum depth bound against malformed/adversarial inputs.
	var scratch [32]byte
	rootIdx := 0
	for row := 63; row >= 0; row-- {
		if (numLeaves>>uint(row))&1 == 0 {
			continue
		}
		bn, rootNode, err := tmp.readSubtree(r, &scratch, true, uint8(row))
		readBytes += bn
		if err != nil {
			return readBytes, err
		}
		tmp.roots[rootIdx] = rootNode
		rootIdx++
	}

	p.mu.Lock()
	defer p.mu.Unlock()
	p.arena = tmp.arena
	p.roots = tmp.roots
	p.leafMap = tmp.leafMap
	p.numLeaves = tmp.numLeaves
	p.full = tmp.full
	return readBytes, nil
}

func (p *Pollard) readSubtree(r io.Reader, scratch *[32]byte, isRoot bool, maxDepth uint8) (int64, nodeIdx, error) {
	n, err := io.ReadFull(r, scratch[:1])
	readBytes := int64(n)
	if err != nil {
		return readBytes, noNode, fmt.Errorf("read node tag: %w", err)
	}
	tag := scratch[0]

	switch tag {
	case tagEmpty:
		if !isRoot {
			return readBytes, noNode, fmt.Errorf("unexpected empty tag in non-root position")
		}
		return readBytes, noNode, nil

	case tagDeadEnd, tagLeaf:
		rem := tag == tagLeaf
		if p.full && !rem {
			return readBytes, noNode, fmt.Errorf("full pollard stream contains unremembered frontier node")
		}
		n, err := io.ReadFull(r, scratch[:])
		readBytes += int64(n)
		if err != nil {
			return readBytes, noNode, fmt.Errorf("read node hash: %w", err)
		}
		var h utreexo.Hash
		copy(h[:], scratch[:])
		if h == emptyHash {
			return readBytes, noNode, fmt.Errorf("invalid empty hash in serialized node")
		}
		idx := p.arena.alloc(h, rem)
		if rem {
			if _, dup := p.leafMap[h]; dup {
				return readBytes, noNode, fmt.Errorf("duplicate remembered leaf hash %s", h)
			}
			p.leafMap[h] = idx
		}
		return readBytes, idx, nil

	case tagInternal:
		if maxDepth == 0 {
			return readBytes, noNode, fmt.Errorf("serialized tree exceeds maximum depth for root")
		}
		ln, lIdx, err := p.readSubtree(r, scratch, false, maxDepth-1)
		readBytes += ln
		if err != nil {
			return readBytes, noNode, err
		}
		rn, rIdx, err := p.readSubtree(r, scratch, false, maxDepth-1)
		readBytes += rn
		if err != nil {
			return readBytes, noNode, err
		}

		leftNode := p.arena.nodeAt(lIdx)
		rightNode := p.arena.nodeAt(rIdx)
		if !leftNode.isRemembered() && !rightNode.isRemembered() &&
			leftNode.isDeadEnd() && rightNode.isDeadEnd() {
			return readBytes, noNode, fmt.Errorf("serialized stream contains prunable pair")
		}

		parentH := utreexo.ParentHash(leftNode.hash, rightNode.hash)
		par := p.arena.alloc(parentH, false)
		parNode := p.arena.nodeAt(par)
		parNode.left = lIdx
		parNode.right = rIdx
		p.arena.nodeAt(lIdx).parent = par
		p.arena.nodeAt(rIdx).parent = par
		return readBytes, par, nil

	default:
		return readBytes, noNode, fmt.Errorf("unknown serialized node tag 0x%02x", tag)
	}
}

// RestoreFrom deserializes a Pollard from r.
func RestoreFrom(r io.Reader) (int64, *Pollard, error) {
	p := New()
	n, err := p.ReadFrom(r)
	if err != nil {
		return n, nil, err
	}
	return n, p, nil
}
