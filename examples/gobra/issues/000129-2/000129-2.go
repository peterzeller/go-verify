// Ported from the Gobra test regressions/issues/000129-2.gobra.

package pkg

func issue() {
	s := []int{4: 20, 1: 10}
	assert(s[2] == 0)
}

func extra1() {
	s := []int{4: 20, 1: 10}
	assert(len(s) == 5)
	assert(cap(s) == 5)
	assert(s[0] == 0)
	assert(s[1] == 10)
	assert(s[4] == 20)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
