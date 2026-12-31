// Ported from the Gobra test regressions/features/slices/slice-type-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = s1`, `_ = s2` are added, because Go rejects unused variables.
func test1() {
	var s1 []int
	_ = s1
	var s2 []bool
	_ = s2
}

func test2(s []bool) {

}

// gobra-diff[code]: `_ = t` is added, because Go rejects unused variables.
func test3(s []int) {
	var t []int
	_ = t
	t = s
}

// gobra-diff[code]: Gobra has `ghost var s []seq[int]`, `ghost var t [][][][]mset[int]`.
func test4() {

}

// gobra-diff[code]: `_ = s` is added, because Go rejects unused variables.
func test5() {
	var s [][2]int
	_ = s
}

func test6(s [][][]bool) {

}

// gobra-diff[code]: Gobra has `ghost var s set[[]set[[]int]]`.
func test7() {

}
