// Ported from the Gobra test regressions/features/arrays/array-ownership-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func test1() {
	var a [4]int
	_ = a
}

func test2(a [4]int) {

}

func test3(a [4]int) {

}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test5() (a [4]int) {

	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test6() (a [4]int) {
	a[2] = 12
	return
}
