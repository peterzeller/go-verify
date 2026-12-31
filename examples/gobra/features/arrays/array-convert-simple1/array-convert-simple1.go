// Ported from the Gobra test regressions/features/arrays/array-convert-simple1.gobra.

package pkg

// gobra-diff[code]: Gobra has `ghost xs := seq(a)`.
func test1() {
	var a [4]int
	a[2] = 42
}

func test2(a [64]int) {

}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test3() (a [42]int) {

	return
}

func test4(a [32]int) {
	assert(false)
}

func test5(a [12]int) {

}

func test6() {
	var a1 [6]int
	a1[2] = 42
	var a2 [8]int
	a2[2] = 42
}

func test7(a [8]int) {

}

func test8(a [12]int, b [12]int) {

}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
