//go:build amd64

package forest

import (
	"encoding/binary"

	"github.com/utreexo/utreexo"
)

//go:noescape
func hasCPUFeatures() (hasAVX2 bool, hasAVX512 bool)

//go:noescape
func sha512Block8AVX512(state *[8][8]uint64, msg *[16][8]uint64)

//go:noescape
func sha512Block4AVX2(state *[8][4]uint64, msg *[16][4]uint64)

var (
	cpuHasAVX2   bool
	cpuHasAVX512 bool
)

func init() {
	cpuHasAVX2, cpuHasAVX512 = hasCPUFeatures()
}

// SHA-512/256 initial vector (FIPS 180-4 section 5.3.6.2).
var sha512_256Init8 = [8][8]uint64{
	{0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c},
	{0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2},
	{0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151},
	{0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd},
	{0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3},
	{0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992},
	{0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa},
	{0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2},
}

var sha512_256Init4 = [8][4]uint64{
	{0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c, 0x22312194fc2bf72c},
	{0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2, 0x9f555fa3c84c64c2},
	{0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151, 0x2393b86b6f53b151},
	{0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd, 0x963877195940eabd},
	{0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3, 0x96283ee2a88effe3},
	{0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992, 0xbe5e1e2553863992},
	{0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa, 0x2b0199fc2c85b8aa},
	{0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2, 0x0eb72ddc81c52ca2},
}

var (
	sha512Pad64Word8_8  = [8]uint64{0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000}
	sha512Pad64Word15_8 = [8]uint64{512, 512, 512, 512, 512, 512, 512, 512}
	sha512Pad64Word8_4  = [4]uint64{0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000}
	sha512Pad64Word15_4 = [4]uint64{512, 512, 512, 512}
)

// parentHashBatchNodes hashes every independent parent p in parents inside a
// subtree256 heap array: nodes[p] = SHA-512/256(nodes[2*p] || nodes[2*p+1]).
func parentHashBatchNodes(nodes *[512]utreexo.Hash, parents []uint16) {
	n := len(parents)
	if n == 0 {
		return
	}
	if n == 1 {
		p := parents[0]
		l := p << 1
		nodes[p] = parentHashNonEmpty(nodes[l], nodes[l+1])
		return
	}
	if cpuHasAVX512 {
		parentHashBatchNodesAVX512(nodes, parents)
		return
	}
	if cpuHasAVX2 {
		parentHashBatchNodesAVX2(nodes, parents)
		return
	}
	parentHashBatchNodesScalar(nodes, parents)
}

func parentHashBatchNodesScalar(nodes *[512]utreexo.Hash, parents []uint16) {
	for _, p := range parents {
		l := p << 1
		nodes[p] = parentHashNonEmpty(nodes[l], nodes[l+1])
	}
}

func parentHashBatchNodesAVX512(nodes *[512]utreexo.Hash, parents []uint16) {
	var state [8][8]uint64
	var msg [16][8]uint64
	msg[8] = sha512Pad64Word8_8
	msg[15] = sha512Pad64Word15_8

	n := len(parents)
	i := 0
	for i < n {
		rem := n - i
		if rem == 1 {
			p := parents[i]
			l := p << 1
			nodes[p] = parentHashNonEmpty(nodes[l], nodes[l+1])
			return
		}
		cnt := 8
		if rem < 8 {
			cnt = rem
		}
		for lane := 0; lane < cnt; lane++ {
			lIdx := parents[i+lane] << 1
			lh := &nodes[lIdx]
			rh := &nodes[lIdx+1]
			msg[0][lane] = binary.BigEndian.Uint64(lh[0:8])
			msg[1][lane] = binary.BigEndian.Uint64(lh[8:16])
			msg[2][lane] = binary.BigEndian.Uint64(lh[16:24])
			msg[3][lane] = binary.BigEndian.Uint64(lh[24:32])
			msg[4][lane] = binary.BigEndian.Uint64(rh[0:8])
			msg[5][lane] = binary.BigEndian.Uint64(rh[8:16])
			msg[6][lane] = binary.BigEndian.Uint64(rh[16:24])
			msg[7][lane] = binary.BigEndian.Uint64(rh[24:32])
		}
		state = sha512_256Init8
		sha512Block8AVX512(&state, &msg)
		for lane := 0; lane < cnt; lane++ {
			out := &nodes[parents[i+lane]]
			binary.BigEndian.PutUint64(out[0:8], state[0][lane])
			binary.BigEndian.PutUint64(out[8:16], state[1][lane])
			binary.BigEndian.PutUint64(out[16:24], state[2][lane])
			binary.BigEndian.PutUint64(out[24:32], state[3][lane])
		}
		i += cnt
	}
}

func parentHashBatchNodesAVX2(nodes *[512]utreexo.Hash, parents []uint16) {
	var state [8][4]uint64
	var msg [16][4]uint64
	msg[8] = sha512Pad64Word8_4
	msg[15] = sha512Pad64Word15_4

	n := len(parents)
	i := 0
	for i < n {
		rem := n - i
		if rem == 1 {
			p := parents[i]
			l := p << 1
			nodes[p] = parentHashNonEmpty(nodes[l], nodes[l+1])
			return
		}
		cnt := 4
		if rem < 4 {
			cnt = rem
		}
		for lane := 0; lane < cnt; lane++ {
			lIdx := parents[i+lane] << 1
			lh := &nodes[lIdx]
			rh := &nodes[lIdx+1]
			msg[0][lane] = binary.BigEndian.Uint64(lh[0:8])
			msg[1][lane] = binary.BigEndian.Uint64(lh[8:16])
			msg[2][lane] = binary.BigEndian.Uint64(lh[16:24])
			msg[3][lane] = binary.BigEndian.Uint64(lh[24:32])
			msg[4][lane] = binary.BigEndian.Uint64(rh[0:8])
			msg[5][lane] = binary.BigEndian.Uint64(rh[8:16])
			msg[6][lane] = binary.BigEndian.Uint64(rh[16:24])
			msg[7][lane] = binary.BigEndian.Uint64(rh[24:32])
		}
		state = sha512_256Init4
		sha512Block4AVX2(&state, &msg)
		for lane := 0; lane < cnt; lane++ {
			out := &nodes[parents[i+lane]]
			binary.BigEndian.PutUint64(out[0:8], state[0][lane])
			binary.BigEndian.PutUint64(out[8:16], state[1][lane])
			binary.BigEndian.PutUint64(out[16:24], state[2][lane])
			binary.BigEndian.PutUint64(out[24:32], state[3][lane])
		}
		i += cnt
	}
}

// parentHashBatchLevels hashes every parent p in parents between two Tier-2
// topTree levels: dst[p] = SHA-512/256(src[2*p] || src[2*p+1]).
func parentHashBatchLevels(src, dst []utreexo.Hash, parents []uint64) {
	n := len(parents)
	if n == 0 {
		return
	}
	if n == 1 {
		p := parents[0]
		l := p << 1
		dst[p] = parentHashNonEmpty(src[l], src[l+1])
		return
	}
	if cpuHasAVX512 {
		parentHashBatchLevelsAVX512(src, dst, parents)
		return
	}
	if cpuHasAVX2 {
		parentHashBatchLevelsAVX2(src, dst, parents)
		return
	}
	for _, p := range parents {
		l := p << 1
		dst[p] = parentHashNonEmpty(src[l], src[l+1])
	}
}

func parentHashBatchLevelsAVX512(src, dst []utreexo.Hash, parents []uint64) {
	var state [8][8]uint64
	var msg [16][8]uint64
	msg[8] = sha512Pad64Word8_8
	msg[15] = sha512Pad64Word15_8

	n := len(parents)
	i := 0
	for i < n {
		rem := n - i
		if rem == 1 {
			p := parents[i]
			l := p << 1
			dst[p] = parentHashNonEmpty(src[l], src[l+1])
			return
		}
		cnt := 8
		if rem < 8 {
			cnt = rem
		}
		for lane := 0; lane < cnt; lane++ {
			lIdx := parents[i+lane] << 1
			lh := &src[lIdx]
			rh := &src[lIdx+1]
			msg[0][lane] = binary.BigEndian.Uint64(lh[0:8])
			msg[1][lane] = binary.BigEndian.Uint64(lh[8:16])
			msg[2][lane] = binary.BigEndian.Uint64(lh[16:24])
			msg[3][lane] = binary.BigEndian.Uint64(lh[24:32])
			msg[4][lane] = binary.BigEndian.Uint64(rh[0:8])
			msg[5][lane] = binary.BigEndian.Uint64(rh[8:16])
			msg[6][lane] = binary.BigEndian.Uint64(rh[16:24])
			msg[7][lane] = binary.BigEndian.Uint64(rh[24:32])
		}
		state = sha512_256Init8
		sha512Block8AVX512(&state, &msg)
		for lane := 0; lane < cnt; lane++ {
			out := &dst[parents[i+lane]]
			binary.BigEndian.PutUint64(out[0:8], state[0][lane])
			binary.BigEndian.PutUint64(out[8:16], state[1][lane])
			binary.BigEndian.PutUint64(out[16:24], state[2][lane])
			binary.BigEndian.PutUint64(out[24:32], state[3][lane])
		}
		i += cnt
	}
}

func parentHashBatchLevelsAVX2(src, dst []utreexo.Hash, parents []uint64) {
	var state [8][4]uint64
	var msg [16][4]uint64
	msg[8] = sha512Pad64Word8_4
	msg[15] = sha512Pad64Word15_4

	n := len(parents)
	i := 0
	for i < n {
		rem := n - i
		if rem == 1 {
			p := parents[i]
			l := p << 1
			dst[p] = parentHashNonEmpty(src[l], src[l+1])
			return
		}
		cnt := 4
		if rem < 4 {
			cnt = rem
		}
		for lane := 0; lane < cnt; lane++ {
			lIdx := parents[i+lane] << 1
			lh := &src[lIdx]
			rh := &src[lIdx+1]
			msg[0][lane] = binary.BigEndian.Uint64(lh[0:8])
			msg[1][lane] = binary.BigEndian.Uint64(lh[8:16])
			msg[2][lane] = binary.BigEndian.Uint64(lh[16:24])
			msg[3][lane] = binary.BigEndian.Uint64(lh[24:32])
			msg[4][lane] = binary.BigEndian.Uint64(rh[0:8])
			msg[5][lane] = binary.BigEndian.Uint64(rh[8:16])
			msg[6][lane] = binary.BigEndian.Uint64(rh[16:24])
			msg[7][lane] = binary.BigEndian.Uint64(rh[24:32])
		}
		state = sha512_256Init4
		sha512Block4AVX2(&state, &msg)
		for lane := 0; lane < cnt; lane++ {
			out := &dst[parents[i+lane]]
			binary.BigEndian.PutUint64(out[0:8], state[0][lane])
			binary.BigEndian.PutUint64(out[8:16], state[1][lane])
			binary.BigEndian.PutUint64(out[16:24], state[2][lane])
			binary.BigEndian.PutUint64(out[24:32], state[3][lane])
		}
		i += cnt
	}
}
