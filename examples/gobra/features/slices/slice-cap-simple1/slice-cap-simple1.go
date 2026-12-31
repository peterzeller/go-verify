// Ported from the Gobra test regressions/features/slices/slice-cap-simple1.gobra.

package pkg

func test1(s []int) {
	n := cap(s)
	assert(0 <= n)
}

func test2(s []int) {
	assert(len(s) <= cap(s))
}

func test3() {
	var s []int
	n := cap(s)
	assert(n == 0)
	assert(len(s) == cap(s))
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test4() (s []int) {

	return
}

func test5(s []int) {
	assert(s != nil)
}

func test6(s []int) {
	assert(false)
}

func test7(s []int) {
	assert(len(s) == cap(s))
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
