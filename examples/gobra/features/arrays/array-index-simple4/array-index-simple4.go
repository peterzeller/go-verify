// Ported from the Gobra test regressions/features/arrays/array-index-simple4.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test1() (a [2]int) {
	a[0] = 1
	a[1] = 2
	return
}

func test2() {
	a := test1()
	assert(a[0] == 1)
	assert(a[1] == 2)
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test3(a [3]int) (r [1][3]int) {
	r[0] = a
	return
}

func test4() {
	var a [3]int
	a[1] = 42
	b := test3(a)
	assert(b[0][0] == 0)
	assert(b[0][1] == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
