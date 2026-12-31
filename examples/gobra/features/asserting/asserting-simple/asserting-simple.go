// Ported from the Gobra test regressions/features/asserting/asserting-simple.gobra.

package pkg

// gobra-diff[code]: Gobra has `return asserting x == x in x`.
func identity(x int) (res int) {
	return x
}

func simple() {
	x := 5
	// the asserting expression evaluates to its body `x > 0`
	assert(x > 0)
}

// gobra-diff[code]: Gobra has `return asserting 0 <= x in (asserting x < 10 in x)`.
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
