// Ported from the Gobra test regressions/features/arrays/array-convert-simple2.gobra.

package pkg

// shared arrays can be converted to sequences as well, but doing so
// requires (read) access to all of their elements
// gobra-diff[code]: Gobra has `ghost xs := seq(a)`.
func test1() {
	var a [4]int
	a[2] = 42
}

func test2(a [4]int) {

}

func test3(p *[4]int) {

}

func test4(p *[4]int) {

}

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func test5() {
	a := [3]int{1, 2, 4}
	_ = a
}
