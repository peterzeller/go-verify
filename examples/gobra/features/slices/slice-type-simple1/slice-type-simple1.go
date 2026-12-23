// Ported from the Gobra test regressions/features/slices/slice-type-simple1.gobra.

package pkg

func test1() {
	var s1 []int
	_ = s1
	var s2 []bool
	_ = s2
}

func test2(s []bool) {

}

func test3(s []int) {
	var t []int
	_ = t
	t = s
}

func test4() {

}

func test5() {
	var s [][2]int
	_ = s
}

func test6(s [][][]bool) {

}

func test7() {

}
