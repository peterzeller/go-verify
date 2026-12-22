// Ported from the Gobra test regressions/issues/000002.gobra.

package pkg

func crash() {
	var x int
	assert(x == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
