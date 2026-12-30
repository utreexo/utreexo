//go:build !amd64

package forest

import "github.com/utreexo/utreexo"

func parentHashBatchNodes(nodes *[512]utreexo.Hash, parents []uint16) {
	for _, p := range parents {
		l := p << 1
		nodes[p] = parentHashNonEmpty(nodes[l], nodes[l+1])
	}
}

func parentHashBatchLevels(src, dst []utreexo.Hash, parents []uint64) {
	for _, p := range parents {
		l := p << 1
		dst[p] = parentHashNonEmpty(src[l], src[l+1])
	}
}
