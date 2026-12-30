package forest

import "runtime"

const (
	// DefaultForestRows is the coordinate space row count (row-63) used by
	// Forest.GetHash, Forest.GetLeafPosition, and canonical BIP-0181 Proof targets.
	DefaultForestRows uint8 = 63

	// defaultMaxCacheMemory is the default combined RAM budget for the Tier-0
	// split tile cache (75%: Tail Nursery + Cold LRU) and Tier-1 midTree LRU
	// cache (25%) when opened on disk.
	defaultMaxCacheMemory int64 = 1 << 30 // 1 GiB
)

type options struct {
	maxCacheMemory     int64
	expectedLiveLeaves uint64
	undoDepth          uint64
	workers            int
}

func defaultOptions() options {
	return options{
		maxCacheMemory:     defaultMaxCacheMemory,
		expectedLiveLeaves: 0,
		undoDepth:          0,
		workers:            0,
	}
}

func (o *options) normalize() {
	if o.maxCacheMemory <= 0 {
		o.maxCacheMemory = defaultMaxCacheMemory
	}
	if o.workers <= 0 {
		o.workers = runtime.GOMAXPROCS(0)
		if o.workers < 1 {
			o.workers = 1
		}
	}
}

// Option configures a Forest opened via Open or NewMemory.
type Option func(*options)

// splitCacheBudgets divides maxCacheMemory into 75% for the Tier-0 tile cache
// (Tail Nursery + Cold LRU) and 25% for the Tier-1 midTree chunk LRU cache.
func splitCacheBudgets(maxCacheMemory int64) (tileBudget, midBudget int64) {
	if maxCacheMemory <= 0 {
		return 0, 0
	}
	midBudget = maxCacheMemory / 4
	tileBudget = maxCacheMemory - midBudget
	return tileBudget, midBudget
}

// WithMaxCacheMemory sets the combined RAM budget in bytes for the Tier-0
// compact split tile cache (75%: Tail Nursery + Cold LRU) and the Tier-1
// midTree chunk LRU cache (25%, backed by row8_roots.dat). This budget applies
// on top of the live position index, tileDir, and Tier-2 topTree.
func WithMaxCacheMemory(bytes int64) Option {
	return func(o *options) {
		o.maxCacheMemory = bytes
	}
}

// WithExpectedLiveLeaves provides an optional presize hint for the live-UTXO
// position index (e.g., ~200_000_000 for Bitcoin mainnet, ~5_000_000 for signet,
// or 0 for tests/regtest to start small and grow dynamically).
func WithExpectedLiveLeaves(n uint64) Option {
	return func(o *options) {
		o.expectedLiveLeaves = n
	}
}

// WithUndoDepth limits the retained on-disk undo history to approximately the
// most recent n blocks (implemented via O(1) old undo-segment unlinking on Flush).
// A value of 0 (the default) retains full undo history all the way back to genesis.
func WithUndoDepth(blocks uint64) Option {
	return func(o *options) {
		o.undoDepth = blocks
	}
}

// WithWorkers sets the number of worker goroutines used by parallel batch
// operations (ApplyBatch, Open rebuilds). Values <= 0 default to runtime.GOMAXPROCS(0).
func WithWorkers(n int) Option {
	return func(o *options) {
		o.workers = n
	}
}
