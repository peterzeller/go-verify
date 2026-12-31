// Ported from the Gobra test regressions/features/stubs/stubs2.gobra.

package main

import "encoding/binary"

// gobra-diff[code]: `_ = x`, `_ = y` are added, because Go rejects unused variables.
func main() {
	m := make([]byte, 2)
	x := binary.LittleEndian.Uint16(m)
	_ = x
	y := binary.BigEndian.Uint16(m)
	_ = y
}
