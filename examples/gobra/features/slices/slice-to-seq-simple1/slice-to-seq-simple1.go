// Ported from the Gobra test regressions/features/slices/slice-to-seq-simple1.gobra.

package pkg

func test1(s []int) {

}

func test2(s []int) {

}

func test3() {
	s := make([]int, 3)
	_ = s
}

func test4() {
	var s []int
	_ = s
}

func test5() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s := a[2:4]
	_ = s
}

func test6(s []int) {

}

// converting a slice only reads the elements within its length; `acc(s)` provides
// access to exactly those elements, and not to the ones within its capacity
func test7(s []int) {

}

func test8(s []int) {

}

func test9(xs ...int) {

}
