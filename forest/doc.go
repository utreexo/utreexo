// Package forest implements a high-performance, crash-safe, 3-tier subtree-tiled
// Utreexo Forest accumulator optimized for Bitcoin mainnet scale on consumer hardware.
//
// Architecture overview:
//   - Pillar 1 (posindex.go): 256-sharded live-UTXO-only Robin Hood position index
//     with backward-shift deletion (zero tombstones, zero GC pointers, 72-bit in-place
//     tags paired with exact 32-byte leaf verification and overflow collision handling).
//   - Pillar 2 (subtree256.go, uppertree.go, tilestore.go): 3-tier subtree-tiled
//     forest partitioned at row 8 (256-leaf tiles) and row 16 (256-tile mid-chunks),
//     backed by a generational hot/cold append-only compact tile store and split
//     Tail Nursery + Cold LRU cache.
//   - Pillar 3 (epoch.go, pool.go): Multi-block fork-join epoch proof engine
//     (ApplyBatch) delivering canonical BIP-0181 proofs bit-for-bit identical to
//     sequential Prove + Modify.
//   - Pillar 4 (checkpoint.go, undo.go): Crash-safe 2-phase Copy-on-Write Flush
//     with checkpoint WAL, alternating CRC32C superblocks, and full-history
//     segmented append-only varint delta-pos undo log supporting genesis-to-tip reorgs.
package forest
