package forest

import (
	"crypto/sha512"
	"math/bits"

	"github.com/utreexo/utreexo"
)

const (
	// tileRows is the height of a Tier-0 tile and a Tier-1 mid-chunk (2^8 = 256 leaves).
	tileRows   = 8
	tileLeaves = 1 << tileRows // 256

	// chunkRows is the height of a Tier-1 mid-chunk in forest rows (2^16 = 65536 leaves).
	chunkRows   = 16
	chunkLeaves = 1 << chunkRows // 65536
)

var emptyHash utreexo.Hash

// parentHashNonEmpty computes SHA-512/256(l || r) when both children are known non-empty.
// Avoiding the empty-hash branches inside bitmask-driven loops keeps the hot path tight.
func parentHashNonEmpty(l, r utreexo.Hash) utreexo.Hash {
	var buf [64]byte
	copy(buf[:32], l[:])
	copy(buf[32:], r[:])
	return sha512.Sum512_256(buf[:])
}

// mask256 represents a 256-bit presence/dirty mask for a 256-leaf subtree.
type mask256 [4]uint64

func (m *mask256) set(idx uint8) {
	m[idx>>6] |= uint64(1) << (idx & 63)
}

func (m *mask256) clear(idx uint8) {
	m[idx>>6] &^= uint64(1) << (idx & 63)
}

func (m mask256) has(idx uint8) bool {
	return (m[idx>>6]>>(idx&63))&1 != 0
}

func (m mask256) isEmpty() bool {
	return (m[0] | m[1] | m[2] | m[3]) == 0
}

func (m mask256) count() int {
	return bits.OnesCount64(m[0]) +
		bits.OnesCount64(m[1]) +
		bits.OnesCount64(m[2]) +
		bits.OnesCount64(m[3])
}

// firstSet returns the smallest index [0, 255] whose bit is set, or -1 if empty.
func (m mask256) firstSet() int {
	for w := 0; w < 4; w++ {
		if m[w] != 0 {
			return w*64 + bits.TrailingZeros64(m[w])
		}
	}
	return -1
}

// rank returns the number of set bits strictly below idx [0..255].
func (m mask256) rank(idx uint8) int {
	w := idx >> 6
	var r int
	for i := uint8(0); i < w; i++ {
		r += bits.OnesCount64(m[i])
	}
	bit := idx & 63
	if bit > 0 {
		r += bits.OnesCount64(m[w] & ((uint64(1) << bit) - 1))
	}
	return r
}

// clearRangeAbove clears all bits >= limit (for truncating a partial tail tile on Undo).
func (m *mask256) clearFrom(limit uint16) {
	if limit >= tileLeaves {
		return
	}
	word := int(limit >> 6)
	bit := limit & 63
	if bit == 0 {
		m[word] = 0
	} else {
		m[word] &= (uint64(1) << bit) - 1
	}
	for w := word + 1; w < 4; w++ {
		m[w] = 0
	}
}

// subtreeHasBits reports whether any bit in mask is set inside the subtree rooted
// at (row, idx), where row in [0..8] and idx in [0..(256>>row)-1].
func subtreeHasBits(m mask256, row uint8, idx uint16) bool {
	switch row {
	case 0:
		return (m[idx>>6]>>(idx&63))&1 != 0
	case 1:
		return (m[idx>>5]>>((idx&31)<<1))&0x3 != 0
	case 2:
		return (m[idx>>4]>>((idx&15)<<2))&0xF != 0
	case 3:
		return (m[idx>>3]>>((idx&7)<<3))&0xFF != 0
	case 4:
		return (m[idx>>2]>>((idx&3)<<4))&0xFFFF != 0
	case 5:
		return (m[idx>>1]>>((idx&1)<<5))&0xFFFFFFFF != 0
	case 6:
		return m[idx] != 0
	case 7:
		base := idx << 1
		return (m[base] | m[base+1]) != 0
	case 8:
		return (m[0] | m[1] | m[2] | m[3]) != 0
	default:
		return false
	}
}

// subtree256 is a zero-allocation, pointer-free 256-leaf binary Merkle subtree
// shared by both Tier 0 (rows 0..7, 256 leaves -> row-8 root) and Tier 1
// (rows 8..15, 256 tile roots -> row-16 root).
//
// Nodes are stored in 1-indexed heap order inside nodes[1..511]:
//   - row 8 (root):   index 1
//   - row r (0..8):   indices [1<<(8-r) .. (2<<(8-r))-1]
//   - row 0 (leaves): indices [256..511] (leaf i at nodes[256+i])
//
// Only nodes whose corresponding bit in m0..m8 is set hold valid hashes; dead
// slots are never read, so reset/loadCompact never zero the 16 KB hash array.
type subtree256 struct {
	nodes [512]utreexo.Hash
	m0    mask256   // row 0: 256 bits
	m1    [2]uint64 // row 1: 128 bits
	m2    uint64    // row 2: 64 bits
	m3    uint32    // row 3: 32 bits
	m4    uint16    // row 4: 16 bits
	m5    uint8     // row 5: 8 bits
	m6    uint8     // row 6: 4 bits
	m7    uint8     // row 7: 2 bits
	m8    uint8     // row 8: 1 bit
}

// reset clears all presence masks without zeroing the 16 KB node array.
func (s *subtree256) reset() {
	s.m0 = mask256{}
	s.m1 = [2]uint64{}
	s.m2 = 0
	s.m3 = 0
	s.m4 = 0
	s.m5 = 0
	s.m6 = 0
	s.m7 = 0
	s.m8 = 0
}

// isEmpty reports whether the subtree has zero live leaves.
func (s *subtree256) isEmpty() bool {
	return s.m8 == 0
}

// liveCount returns the number of live leaves in the subtree.
func (s *subtree256) liveCount() int {
	return s.m0.count()
}

// isLive reports whether the node at (row, idx) has at least one live leaf.
func (s *subtree256) isLive(row uint8, idx uint16) bool {
	switch row {
	case 0:
		return (s.m0[idx>>6]>>(idx&63))&1 != 0
	case 1:
		return (s.m1[idx>>6]>>(idx&63))&1 != 0
	case 2:
		return (s.m2>>idx)&1 != 0
	case 3:
		return (s.m3>>idx)&1 != 0
	case 4:
		return (s.m4>>idx)&1 != 0
	case 5:
		return (s.m5>>idx)&1 != 0
	case 6:
		return (s.m6>>idx)&1 != 0
	case 7:
		return (s.m7>>idx)&1 != 0
	case 8:
		return s.m8 != 0
	default:
		return false
	}
}

// root returns the row-8 root hash of the subtree, or emptyHash if empty.
func (s *subtree256) root() utreexo.Hash {
	if s.m8 == 0 {
		return emptyHash
	}
	return s.nodes[1]
}

// nodeHash returns the hash at (row, idx), or emptyHash if that node is empty.
func (s *subtree256) nodeHash(row uint8, idx uint16) utreexo.Hash {
	if !s.isLive(row, idx) {
		return emptyHash
	}
	return s.nodes[(1<<(tileRows-row))+int(idx)]
}

// leafHash returns the hash of leaf idx [0..255], or emptyHash if dead/empty.
func (s *subtree256) leafHash(idx uint8) utreexo.Hash {
	if !s.m0.has(idx) {
		return emptyHash
	}
	return s.nodes[256+int(idx)]
}

// setLeaf sets leaf idx to h (clearing its live bit if h == emptyHash).
// Caller must invoke rebuildAll or updateDirty afterward to refresh rows 1..8.
func (s *subtree256) setLeaf(idx uint8, h utreexo.Hash) {
	if h == emptyHash {
		s.m0.clear(idx)
		return
	}
	s.m0.set(idx)
	s.nodes[256+int(idx)] = h
}

// loadCompact populates the subtree from a compact (mask, liveHashes) representation
// and rebuilds all live internal nodes in bottom-up bit-sparse order.
func (s *subtree256) loadCompact(mask mask256, liveHashes []utreexo.Hash) {
	s.reset()
	if mask.isEmpty() {
		return
	}
	s.m0 = mask
	pos := 0
	for w := 0; w < 4; w++ {
		word := mask[w]
		base := 256 + w*64
		for word != 0 {
			b := bits.TrailingZeros64(word)
			s.nodes[base+b] = liveHashes[pos]
			pos++
			word &= word - 1
		}
	}
	s.rebuildAll()
}

// exportCompact packs all live leaves in ascending index order into dst[:0].
func (s *subtree256) exportCompact(dst []utreexo.Hash) (mask256, []utreexo.Hash) {
	dst = dst[:0]
	for w := 0; w < 4; w++ {
		word := s.m0[w]
		base := 256 + w*64
		for word != 0 {
			b := bits.TrailingZeros64(word)
			dst = append(dst, s.nodes[base+b])
			word &= word - 1
		}
	}
	return s.m0, dst
}

// rebuildAll computes m1..m8 and all live internal node hashes from m0 and nodes[256..511].
// It visits only active pairs, batching independent sibling pairs per row into
// multi-buffer SIMD SHA-512/256 (8-way AVX-512 / 4-way AVX2).
func (s *subtree256) rebuildAll() {
	s.m1 = [2]uint64{}
	s.m2 = 0
	s.m3 = 0
	s.m4 = 0
	s.m5 = 0
	s.m6 = 0
	s.m7 = 0
	s.m8 = 0

	var hashQ [128]uint16
	qLen := 0

	// Row 0 -> Row 1 (256 -> 128)
	for w := 0; w < 4; w++ {
		word := s.m0[w]
		if word == 0 {
			continue
		}
		pairs := (word | (word >> 1)) & 0x5555555555555555
		dstW := w >> 1
		dstShift := uint((w & 1) * 32)
		leafBase := 256 + w*64
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs) // even: 0, 2, ..., 62
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := leafBase + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m1[dstW] |= uint64(1) << (dstShift + uint(b>>1))
			pairs &= pairs - 1
		}
	}
	if qLen > 0 {
		parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		qLen = 0
	}

	// Row 1 -> Row 2 (128 -> 64)
	for w := 0; w < 2; w++ {
		word := s.m1[w]
		if word == 0 {
			continue
		}
		pairs := (word | (word >> 1)) & 0x5555555555555555
		dstShift := uint(w * 32)
		nodeBase := 128 + w*64
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := nodeBase + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m2 |= uint64(1) << (dstShift + uint(b>>1))
			pairs &= pairs - 1
		}
	}
	if qLen > 0 {
		parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		qLen = 0
	}

	// Row 2 -> Row 3 (64 -> 32)
	if word := s.m2; word != 0 {
		pairs := (word | (word >> 1)) & 0x5555555555555555
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 64 + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m3 |= uint32(1) << uint(b>>1)
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	// Row 3 -> Row 4 (32 -> 16)
	if word := s.m3; word != 0 {
		pairs := (word | (word >> 1)) & 0x55555555
		for pairs != 0 {
			b := bits.TrailingZeros32(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 32 + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m4 |= uint16(1) << uint(b>>1)
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	// Row 4 -> Row 5 (16 -> 8)
	if word := s.m4; word != 0 {
		pairs := (word | (word >> 1)) & 0x5555
		for pairs != 0 {
			b := bits.TrailingZeros16(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 16 + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m5 |= uint8(1) << uint(b>>1)
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	// Row 5 -> Row 6 (8 -> 4)
	if word := s.m5; word != 0 {
		pairs := (word | (word >> 1)) & 0x55
		for pairs != 0 {
			b := bits.TrailingZeros8(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 8 + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m6 |= uint8(1) << uint(b>>1)
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	// Row 6 -> Row 7 (4 -> 2)
	if word := s.m6; word != 0 {
		pairs := (word | (word >> 1)) & 0x05
		for pairs != 0 {
			b := bits.TrailingZeros8(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 4 + b
			parentIdx := leftIdx >> 1
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
			} else {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
			}
			s.m7 |= uint8(1) << uint(b>>1)
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		}
	}

	// Row 7 -> Row 8 (2 -> 1)
	if word := s.m7; word != 0 {
		leftLive := word&1 != 0
		rightLive := (word>>1)&1 != 0
		if leftLive && rightLive {
			s.nodes[1] = parentHashNonEmpty(s.nodes[2], s.nodes[3])
		} else if leftLive {
			s.nodes[1] = s.nodes[2]
		} else {
			s.nodes[1] = s.nodes[3]
		}
		s.m8 = 1
	}
}

// updateDirty incrementally recomputes only the ancestors of leaves marked in dirty0.
// The caller must have already updated s.m0 and s.nodes[256+idx] for every dirty leaf.
// Independent sibling pairs at each row are batched into multi-buffer SIMD SHA-512/256.
func (s *subtree256) updateDirty(dirty0 mask256) {
	if dirty0.isEmpty() {
		return
	}

	var hashQ [128]uint16
	qLen := 0

	var dirty1 [2]uint64
	// Row 0 -> Row 1
	for w := 0; w < 4; w++ {
		dw := dirty0[w]
		if dw == 0 {
			continue
		}
		pairs := (dw | (dw >> 1)) & 0x5555555555555555
		word := s.m0[w]
		dstW := w >> 1
		dstShift := uint((w & 1) * 32)
		leafBase := 256 + w*64
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := leafBase + b
			parentIdx := leftIdx >> 1
			pBit := uint64(1) << (dstShift + uint(b>>1))
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m1[dstW] |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m1[dstW] |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m1[dstW] |= pBit
			} else {
				s.m1[dstW] &^= pBit
			}
			dirty1[dstW] |= pBit
			pairs &= pairs - 1
		}
	}
	if qLen > 0 {
		parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		qLen = 0
	}

	var dirty2 uint64
	// Row 1 -> Row 2
	for w := 0; w < 2; w++ {
		dw := dirty1[w]
		if dw == 0 {
			continue
		}
		pairs := (dw | (dw >> 1)) & 0x5555555555555555
		word := s.m1[w]
		dstShift := uint(w * 32)
		nodeBase := 128 + w*64
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := nodeBase + b
			parentIdx := leftIdx >> 1
			pBit := uint64(1) << (dstShift + uint(b>>1))
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m2 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m2 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m2 |= pBit
			} else {
				s.m2 &^= pBit
			}
			dirty2 |= pBit
			pairs &= pairs - 1
		}
	}
	if qLen > 0 {
		parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		qLen = 0
	}

	var dirty3 uint32
	// Row 2 -> Row 3
	if dirty2 != 0 {
		pairs := (dirty2 | (dirty2 >> 1)) & 0x5555555555555555
		word := s.m2
		for pairs != 0 {
			b := bits.TrailingZeros64(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 64 + b
			parentIdx := leftIdx >> 1
			pBit := uint32(1) << uint(b>>1)
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m3 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m3 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m3 |= pBit
			} else {
				s.m3 &^= pBit
			}
			dirty3 |= pBit
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	var dirty4 uint16
	// Row 3 -> Row 4
	if dirty3 != 0 {
		pairs := (dirty3 | (dirty3 >> 1)) & 0x55555555
		word := s.m3
		for pairs != 0 {
			b := bits.TrailingZeros32(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 32 + b
			parentIdx := leftIdx >> 1
			pBit := uint16(1) << uint(b>>1)
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m4 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m4 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m4 |= pBit
			} else {
				s.m4 &^= pBit
			}
			dirty4 |= pBit
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	var dirty5 uint8
	// Row 4 -> Row 5
	if dirty4 != 0 {
		pairs := (dirty4 | (dirty4 >> 1)) & 0x5555
		word := s.m4
		for pairs != 0 {
			b := bits.TrailingZeros16(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 16 + b
			parentIdx := leftIdx >> 1
			pBit := uint8(1) << uint(b>>1)
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m5 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m5 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m5 |= pBit
			} else {
				s.m5 &^= pBit
			}
			dirty5 |= pBit
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	var dirty6 uint8
	// Row 5 -> Row 6
	if dirty5 != 0 {
		pairs := (dirty5 | (dirty5 >> 1)) & 0x55
		word := s.m5
		for pairs != 0 {
			b := bits.TrailingZeros8(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 8 + b
			parentIdx := leftIdx >> 1
			pBit := uint8(1) << uint(b>>1)
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m6 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m6 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m6 |= pBit
			} else {
				s.m6 &^= pBit
			}
			dirty6 |= pBit
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
			qLen = 0
		}
	}

	var dirty7 uint8
	// Row 6 -> Row 7
	if dirty6 != 0 {
		pairs := (dirty6 | (dirty6 >> 1)) & 0x05
		word := s.m6
		for pairs != 0 {
			b := bits.TrailingZeros8(pairs)
			leftLive := (word>>uint(b))&1 != 0
			rightLive := (word>>uint(b+1))&1 != 0
			leftIdx := 4 + b
			parentIdx := leftIdx >> 1
			pBit := uint8(1) << uint(b>>1)
			if leftLive && rightLive {
				hashQ[qLen] = uint16(parentIdx)
				qLen++
				s.m7 |= pBit
			} else if leftLive {
				s.nodes[parentIdx] = s.nodes[leftIdx]
				s.m7 |= pBit
			} else if rightLive {
				s.nodes[parentIdx] = s.nodes[leftIdx+1]
				s.m7 |= pBit
			} else {
				s.m7 &^= pBit
			}
			dirty7 |= pBit
			pairs &= pairs - 1
		}
		if qLen > 0 {
			parentHashBatchNodes(&s.nodes, hashQ[:qLen])
		}
	}

	// Row 7 -> Row 8
	if dirty7 != 0 {
		leftLive := s.m7&1 != 0
		rightLive := (s.m7>>1)&1 != 0
		if leftLive && rightLive {
			s.nodes[1] = parentHashNonEmpty(s.nodes[2], s.nodes[3])
			s.m8 = 1
		} else if leftLive {
			s.nodes[1] = s.nodes[2]
			s.m8 = 1
		} else if rightLive {
			s.nodes[1] = s.nodes[3]
			s.m8 = 1
		} else {
			s.m8 = 0
		}
	}
}

// leafPath computes the collapsed logical descent (relDepth, relBits) from
// ancestor row topRow (0..8) down to live leaf localIdx.
// relBits is MSB-first (topmost branch at bit relDepth-1, bottommost at bit 0),
// so descending from an anchor position in row-63 space is (anchor << relDepth) | uint64(relBits).
func (s *subtree256) leafPath(localIdx uint8, topRow uint8) (relDepth uint8, relBits uint8, ok bool) {
	if !s.m0.has(localIdx) {
		return 0, 0, false
	}
	cur := uint16(localIdx)
	for r := uint8(0); r < topRow; r++ {
		if s.isLive(r, cur^1) {
			relBits |= uint8(cur&1) << relDepth
			relDepth++
		}
		cur >>= 1
	}
	return relDepth, relBits, true
}

// localTarget records a target leaf's logical descent relative to its subtree anchor.
type localTarget struct {
	localIdx uint8
	relDepth uint8
	relBits  uint8
}

// localProofFrag records a needed sibling hash and its logical descent relative
// to its subtree anchor.
type localProofFrag struct {
	relDepth uint8
	relBits  uint8
	hash     utreexo.Hash
}

// proveSubtree runs a zero-allocation top-down DFS over the subtree rooted at
// (rootRow, rootIdx), emitting every targeted leaf's relative logical path into
// outTargets and every non-targeted live sibling hash into outFrags.
// Every bit set in delMask inside (rootRow, rootIdx) must be live in s.m0.
func (s *subtree256) proveSubtree(
	rootRow uint8,
	rootIdx uint16,
	delMask mask256,
	outTargets *[]localTarget,
	outFrags *[]localProofFrag,
) {
	if !subtreeHasBits(delMask, rootRow, rootIdx) {
		return
	}

	type frame struct {
		row      uint8
		idx      uint16
		relDepth uint8
		relBits  uint8
	}
	// Stack depth is at most 9 (rows 8 down to 0, pushing right before left).
	var stack [16]frame
	sp := 1
	stack[0] = frame{row: rootRow, idx: rootIdx}

	for sp > 0 {
		sp--
		f := stack[sp]
		if f.row == 0 {
			*outTargets = append(*outTargets, localTarget{
				localIdx: uint8(f.idx),
				relDepth: f.relDepth,
				relBits:  f.relBits,
			})
			continue
		}

		childRow := f.row - 1
		leftIdx := f.idx << 1
		rightIdx := leftIdx | 1
		leftLive := s.isLive(childRow, leftIdx)
		rightLive := s.isLive(childRow, rightIdx)

		if !leftLive {
			// Unary move-up from right child.
			stack[sp] = frame{row: childRow, idx: rightIdx, relDepth: f.relDepth, relBits: f.relBits}
			sp++
			continue
		}
		if !rightLive {
			// Unary move-up from left child.
			stack[sp] = frame{row: childRow, idx: leftIdx, relDepth: f.relDepth, relBits: f.relBits}
			sp++
			continue
		}

		// Real logical branch: both children are live.
		leftDel := subtreeHasBits(delMask, childRow, leftIdx)
		rightDel := subtreeHasBits(delMask, childRow, rightIdx)
		nextDepth := f.relDepth + 1
		leftBits := f.relBits << 1
		rightBits := leftBits | 1

		if leftDel && !rightDel {
			*outFrags = append(*outFrags, localProofFrag{
				relDepth: nextDepth,
				relBits:  rightBits,
				hash:     s.nodes[(1<<(tileRows-childRow))+int(rightIdx)],
			})
			stack[sp] = frame{row: childRow, idx: leftIdx, relDepth: nextDepth, relBits: leftBits}
			sp++
		} else if !leftDel && rightDel {
			*outFrags = append(*outFrags, localProofFrag{
				relDepth: nextDepth,
				relBits:  leftBits,
				hash:     s.nodes[(1<<(tileRows-childRow))+int(leftIdx)],
			})
			stack[sp] = frame{row: childRow, idx: rightIdx, relDepth: nextDepth, relBits: rightBits}
			sp++
		} else {
			// Both subtrees contain targets (detwinned). Push right first so left is popped first.
			stack[sp] = frame{row: childRow, idx: rightIdx, relDepth: nextDepth, relBits: rightBits}
			sp++
			stack[sp] = frame{row: childRow, idx: leftIdx, relDepth: nextDepth, relBits: leftBits}
			sp++
		}
	}
}

// descendLogical descends from (startRow, startIdx) by up to remaining logical steps
// governed by the low `remaining` bits of pathBits (MSB first).
//
// Return values:
//   - If remaining reaches 0 inside the subtree: (nodeHash, 0, 0, true).
//   - If row reaches 0 with remaining > 0 (e.g., exiting Tier 1 into Tier 0):
//     (emptyHash, leafIdx, remaining, false).
//   - If the starting node is empty: (emptyHash, 0, 0, true) with emptyHash.
func (s *subtree256) descendLogical(
	startRow uint8,
	startIdx uint16,
	remaining uint8,
	pathBits uint64,
) (hash utreexo.Hash, exitLeaf uint8, remOut uint8, resolved bool) {
	if !s.isLive(startRow, startIdx) {
		return emptyHash, 0, 0, true
	}

	row := startRow
	idx := startIdx
	for remaining > 0 {
		if row == 0 {
			return emptyHash, uint8(idx), remaining, false
		}
		childRow := row - 1
		leftIdx := idx << 1
		rightIdx := leftIdx | 1
		leftLive := s.isLive(childRow, leftIdx)
		rightLive := s.isLive(childRow, rightIdx)

		if !leftLive {
			row = childRow
			idx = rightIdx
			continue
		}
		if !rightLive {
			row = childRow
			idx = leftIdx
			continue
		}

		// Both children live: consume one logical path bit.
		remaining--
		if (pathBits>>remaining)&1 == 0 {
			row = childRow
			idx = leftIdx
		} else {
			row = childRow
			idx = rightIdx
		}
	}

	return s.nodes[(1<<(tileRows-row))+int(idx)], 0, 0, true
}
