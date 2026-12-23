// Ported from the Gobra test regressions/features/loops/loops-continue4.gobra.

package pkg

func foo() {
	for true {
		continue
	}
	for true {
		continue
	}
	assert(false)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
