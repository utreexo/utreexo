//go:build linux && arm64

package forest

import (
	"os"
	"syscall"
)

const (
	sysFadvise64Arm64 = 223
	posixFadvDontNeed = 4
)

// fadviseDontNeed advises the kernel to drop flushed write-only pages (e.g., undo
// segments) from the page cache so live tile segments remain resident.
func fadviseDontNeed(f *os.File, off, length int64) {
	if f == nil || length <= 0 {
		return
	}
	_, _, _ = syscall.Syscall6(
		sysFadvise64Arm64,
		f.Fd(),
		uintptr(off),
		uintptr(length),
		uintptr(posixFadvDontNeed),
		0, 0,
	)
}
