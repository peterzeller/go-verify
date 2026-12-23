// Ported from the Gobra test regressions/issues/000713.gobra.

package issue000713

func foo() {
	f := func() {

	}
	assert(f != nil)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
