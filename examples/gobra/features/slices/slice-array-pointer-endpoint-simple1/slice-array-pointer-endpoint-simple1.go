// Ported from the Gobra test regressions/features/slices/slice-array-pointer-endpoint-simple1.gobra.

package pkg

// tests bound checks during type checking
func zeroLengthArray() {
	underlyingArray := new([0]int)
	x := underlyingArray[0:0]
	assert(x != nil)
	_ = underlyingArray[0:0:0]
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
