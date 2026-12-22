// Ported from the Gobra test regressions/features/asserting/asserting-simple.gobra.

package pkg

func identity(x int) (res int) {
	return x
}

func simple() {
	x := 5
	// the asserting expression evaluates to its body `x > 0`
	assert(x > 0)
}

func nested(x int) (res int) {
	return x
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
