// Ported from the Gobra test regressions/features/loops/loops-continue-label4.gobra.

package pkg

func foo() {
	var x = 1
l:
	for i := 0; i < 10; i++ {
		for j := 0; j < 10; j++ {
			continue l
			x++
		}
	}
	for i := 0; i < 10; i++ {
		continue
		x++
	}
	assert(x == 1)
}

func bar() {
	for i := 0; i < 10; i++ {
		continue
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
