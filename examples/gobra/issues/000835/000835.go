// Ported from the Gobra test regressions/issues/000835.gobra.

package issue000835

// A slice of two different low values: every element is low.
func test0() {
	v3 := []interface{}{'a', 'b'}
	assert(len(v3) == 2)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
