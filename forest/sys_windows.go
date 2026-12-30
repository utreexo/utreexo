//go:build !unix

package forest

// syncDir is a no-op on non-Unix platforms (such as Windows) where opening
// a directory for fsync is not supported.
func syncDir(_ string) error {
	return nil
}
