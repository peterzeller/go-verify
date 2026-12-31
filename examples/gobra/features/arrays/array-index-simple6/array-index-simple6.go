// Ported from the Gobra test regressions/features/arrays/array-index-simple6.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test1() (flag [1]bool) {
	flag[0] = true
	return
}

func test2() {
	a := test1()
	assert(a[0])
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test3() (flag [1]bool) {
	flag[0] = true
	return
}

func test4() {
	a := test3()
	assert(a[0])
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
