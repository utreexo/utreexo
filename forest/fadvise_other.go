//go:build !(linux && (amd64 || arm64))

package forest

import "os"

func fadviseDontNeed(_ *os.File, _, _ int64) {}
