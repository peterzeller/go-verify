// Ported from the Gobra test regressions/features/loops/loops-continue3.gobra.

package pkg

func foo() {
	var i int = 0
	var j int = 0
	for ; i < 10; i++ {
		if i == 5 {
			continue
		}
		j++
	}
	assert(j == 9)
	assert(0 <= i)
	assert(i <= 10)
	assert(!(i < 5) || i == j)
	assert(!(i == 5) || j == 5)
	assert(!(i > 5) || i == j+1)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
