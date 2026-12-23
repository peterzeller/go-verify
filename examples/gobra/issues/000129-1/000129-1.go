// Ported from the Gobra test regressions/issues/000129-1.gobra.

package pkg

func issue() {
	assert([4]int{3: 2, 1: 5}[2] == 0)
}

func extra1() {
	a := [4]int{1, 2}
	assert(a[1] == 2)
	assert(a[2] == 0)
	assert([4]int{1, 2} == [4]int{1, 2, 0, 0})
	assert([4]int{1: 10} == [4]int{0, 10, 0, 0})
	assert([4]int{} == [4]int{0, 0, 0, 0})
}

func extra2() {
	a := [4]int{2: 20, 1: 10}
	assert(a == [4]int{0, 10, 20, 0})
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
