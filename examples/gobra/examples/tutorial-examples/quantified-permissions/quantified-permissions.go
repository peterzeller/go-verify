// Ported from the Gobra test regressions/examples/tutorial-examples/quantified-permissions.gobra.

package tutorial

func addToSlice(s []int, n int) {
	for i := 0; i < len(s); i += 1 {
		s[i] = s[i] + n
	}
}

func addToSliceClient() {
	s := make([]int, 10)
	assert1(s)
	addToSlice(s, 10)
	assert2(s)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(s []int) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(s []int) {}
