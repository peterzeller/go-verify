// Ported from the Gobra test regressions/features/slices/slice-type-simple2.gobra.

package pkg

// gobra-diff[code]: `_ = a`, `_ = b`, `_ = c`, `_ = d` are added, because Go rejects unused variables.
func test1() {
	var a [2][]int
	_ = a
	var b [3][2][]bool
	_ = b
	var c [4][][3][][2][][1][]bool
	_ = c
	var d [][4][][3][][2][][1]bool
	_ = d
}

func test2() {
	var a [2][]int
	s := a[0]
	assert(s == nil)
	assert(len(s) == 0)
	assert(cap(s) == 0)
}

func test3() {
	var a [2][]int
	s := a[0]
	assert(s == nil)
	assert(len(s) == 0)
	assert(cap(s) == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
