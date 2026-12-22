// Ported from the Gobra test regressions/features/no_semicolons/ternary_operator/ternary-operator1.gobra.

package pkg

func test() {
	assert(!(!(1 == 1)) || false)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
