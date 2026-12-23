// Ported from the Gobra test regressions/issues/000121.gobra.

package pkg

func foo1() {
	var a [4]int
	assert(len(a) == 4)
}

func foo2() {
	var a [0]int
	assert(len(a) == 0)
}

func foo3() {
	var a [4]int
	assert(len(a) == 4)
}

func foo4() {
	var a [0]int
	assert(len(a) == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
