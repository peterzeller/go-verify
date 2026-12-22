// Ported from the Gobra test regressions/features/no_semicolons/multi-assign.gobra.

package pkg

func foo() {
	x, y, z := 1, 2, 3
	y, z, x = z, x, y
	assert(x == 2)
	assert(y == 3)
	assert(z == 1)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
