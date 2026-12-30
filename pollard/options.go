package pollard

import "github.com/utreexo/utreexo"

// DefaultForestRows is the canonical BIP-0181 coordinate space row count (63)
// used by Proof.Targets, GetHash, GetLeafPosition, and partial-proof helpers.
const DefaultForestRows uint8 = 63

var emptyHash utreexo.Hash

type config struct {
	full          bool
	expectedNodes int
}

// Option configures a Pollard created by New.
type Option func(*config)

// WithFull configures the Pollard to remember every added leaf (and resurrect
// deleted leaves as remembered during Undo), disabling Prune and PruneAll.
func WithFull(full bool) Option {
	return func(c *config) {
		c.full = full
	}
}

// WithExpectedNodes provides an initial sizing hint for the remembered leaf map.
func WithExpectedNodes(n int) Option {
	return func(c *config) {
		if n > 0 {
			c.expectedNodes = n
		}
	}
}
