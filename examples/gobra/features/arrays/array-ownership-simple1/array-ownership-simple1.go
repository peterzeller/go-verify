// Ported from the Gobra test regressions/features/arrays/array-ownership-simple1.gobra.

package pkg

func test1() {
	var a [4]int
	_ = a
}

func test2(a [4]int) {

}

func test3(a [4]int) {

}

func test5() (a [4]int) {

	return
}

func test6() (a [4]int) {
	a[2] = 12
	return
}
