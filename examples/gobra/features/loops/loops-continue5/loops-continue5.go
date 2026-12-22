// Ported from the Gobra test regressions/features/loops/loops-continue5.gobra.

package pkg

func foo() {
	var x = false
	for i := 1; i < 10; i++ {
		continue
		x = true
	}
	for i := 1; i < 10; i++ {
		continue
		x = true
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
