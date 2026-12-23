// Ported from the Gobra test regressions/features/loops/loops-break-label1.gobra.

package pkg

func foo() {
l:
	for true {
		for true {
			break l
		}
		assert(false)
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
