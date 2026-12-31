// Ported from the Gobra test regressions/features/slices/slice-index-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = n` is added, because Go rejects unused variables.
func test1(s []int) {
	n := s[0]
	_ = n
}

// gobra-diff[code]: `_ = a`, `_ = b` are added, because Go rejects unused variables.
func test2(s []int) {
	a := s[0]
	_ = a
	b := s[1]
	_ = b
}

func test3(s [][]int) {
	t := s[0]
	n := t[0]
	assert(n == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
