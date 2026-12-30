// Package pollard implements a fresh, compact, pointer-free slab-indexed Utreexo
// Pollard accumulator designed for Compact State Nodes (CSNs) on memory-limited
// devices.
//
// # Design Overview
//
// Unlike the original niece/aunt pointer Pollard or hash-keyed MapPollard, this
// implementation stores a standard full-binary sparse Merkle tree inside a
// chunked, pointer-free slab arena:
//
//   - Standard binary tree links (parent, left, right): Every internal node has
//     both left and right children; every frontier node has neither. This removes
//     all niece/aunt pointer indirection and makes Modify, Ingest, Prune, Prove,
//     and Undo simple, direct structural operations.
//   - 48-byte zero-GC-pointer nodes: Links are compact uint32 arena indices
//     (supporting up to 4 billion nodes). Each node is exactly 48 bytes (32B hash
//   - 3*4B indices + 4B flags) stored in 48 KiB noscan slabs, cutting node
//     memory by ~4x compared to MapPollard and eliminating GC pointer scanning.
//   - Remembered-leaf-only index: leafMap indexes only explicitly remembered
//     leaves (not internal or sibling proof nodes), keeping map overhead
//     proportional to the cached mempool leaf count rather than total tree nodes.
//   - Automatic pruning and compaction: Unneeded subtrees are pruned immediately
//     during Modify, Prune, and Undo, and the slab arena automatically compacts
//     to release memory back to the runtime after large cache spikes drain.
//   - Unified row-63 coordinates: Proof.Targets, GetHash, GetLeafPosition,
//     GetMissingPositions, VerifyPartialProof, and MakeProofFull all use
//     canonical BIP-0181 row-63 (DefaultForestRows) coordinates.
package pollard
