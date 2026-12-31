// Ported from the Gobra test regressions/features/arrays/array-index-simple5.gobra.

package pkg

func test1(a [2]int) {
	assert(false)
}

func test2(a [3]int) {
	assert(false)
}

func test3(a [2]int) {
	assert(a[1] == 42)
}

func test4(n int, a [64]int) {
	assert(n == cap(a))
}

func test5(n int, a [128]int) {
	assert(n == len(a))
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test6() (a [4]int) {

	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test7() (b [4]int) {
	var a [4]int
	assert(a == b)
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test8(a [4]int) (b [4]int) {
	b = a
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test9(a [2]int) (b [3][2]int) {
	b[1] = a
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test10() (res [2]bool) {
	res[0] = true
	res[1] = false
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
