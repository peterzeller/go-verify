// Ported from the Gobra test regressions/features/slices/slice-length-simple1.gobra.

package pkg

func test1(s []int) {
	n := len(s)
	assert(0 <= n)
}

func test2() {
	var s []bool
	assert(len(s) == 0)
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test3() (s []int) {

	return
}

func test4(s []int) {
	assert(s != nil)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
