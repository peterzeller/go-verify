// Ported from the Gobra test regressions/features/loops/loops-continue-label2.gobra.

package pkg

func foo() {
	var s int = 0
	var i int = 0
l:
	for ; i < 10; i++ {
		for j := 0; j < 10; j++ {
			for k := 0; k < 10; k++ {
				s += 1
				continue l
			}
		}
	}
	assert(s == 10)
	assert(s == i)
	assert(0 <= i)
	assert(i <= 10)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
