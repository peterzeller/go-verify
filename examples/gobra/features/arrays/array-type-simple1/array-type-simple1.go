// Ported from the Gobra test regressions/features/arrays/array-type-simple1.gobra.

package pkg

func test1(a [12]int) {

}

func test2() {
	var a [42]bool
	_ = a
}

func test3(a [12]int) {
	var b [12]int
	_ = b
	b = a
}

func test4(a [2]int, b [2]int) {

}
