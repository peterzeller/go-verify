// Ported from the Gobra test regressions/issues/000177.gobra.

package pkg

func f(p int, q int) bool {
	return true
}

func test(p int, s []int) {
	assert1(s, p)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(s []int, p int) {}
