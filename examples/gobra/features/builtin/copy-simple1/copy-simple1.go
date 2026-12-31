// Ported from the Gobra test regressions/features/builtin/copy-simple1.gobra.

package builtin

// gobra-diff[code]: Gobra has `n1 := copy(s, a[0:], p)`.
func test1() {
	var a = []int{0, 1, 2, 3, 4, 5, 6, 7}
	var s = make([]int, 6)
	n1 := copy(s, a[0:])
	// n1 == 6, s == []int{0, 1, 2, 3, 4, 5}
	assert(n1 == 6)
	assert(s[0] == 0)
	assert(s[1] == 1)
	assert(s[2] == 2)
	assert(s[3] == 3)
	assert(s[4] == 4)
	assert(s[5] == 5)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
