// Ported from the Gobra test regressions/features/loops/loops-continue-label1.gobra.

package pkg

func foo() {
	var x = false
l:
	for true {
		for true {
			assert(x == false)
			continue l
			x = true
		}
		assert(false)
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
