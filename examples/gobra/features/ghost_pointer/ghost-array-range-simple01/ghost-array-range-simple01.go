// Ported from the Gobra test regressions/features/ghost_pointer/ghost-array-range-simple01.gobra.

package GhostArrayRangeSimple01

// gobra-diff[code]: Gobra declares `func GhostFunc() (x [2]gpointer[int])`.
// gobra-diff[code]: Gobra has `arr@ := [2]gpointer[int]{ new(int), new(int) }`.
func GhostFunc() (x [2]*int) {
	arr := [2]*int{new(int), new(int)}
	return arr
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func GhostRangeOverActualPts(p [2]*int) {
	for i, j := range p {
		assert(j != nil)
		v := *j
		_ = v
		v = *p[i]
	}
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func GhostRangeOverGhostPts() {
	x := GhostFunc()
	for i, j := range x {
		assert(j != nil)
		v := *j
		_ = v
		v = *x[i]
		// assigning should be possible:
		*j = 42
	}
}

// gobra-diff[code]: `_ = element` is added, because Go rejects unused variables.
func GhostRangeOverGhostPtrToInts() {
	arr := [2]int{0, 1}
	p := &arr
	var element int
	_ = element
	for element = range *p {

	}
}

// gobra-diff[code]: `_ = element` is added, because Go rejects unused variables.
func ActualRangeOverPtrToInts() {
	arr := [2]int{0, 1}
	p := &arr
	var element int
	_ = element
	for element = range *p {

	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
