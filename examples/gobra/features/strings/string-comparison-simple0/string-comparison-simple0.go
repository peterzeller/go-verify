// Ported from the Gobra test regressions/features/strings/string-comparison-simple0.gobra.

package pkg

// tests string equalities at verification time
func equivalentSpellings() {
	assert("a" == "\x61")
	assert("a" == "\u0061")
	assert("a" == `a`)
	assert("\xff" != "\u00ff")
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
