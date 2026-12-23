// Ported from the Gobra test regressions/features/loops/loops-continue-label3.gobra.

package pkg

func foo() {
	var x = false
l:
	for i := 0; i < 10; i++ {
		for j := 0; j < 10; j++ {
			continue l
			x = true
		}
	}
	assert(x == false)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
