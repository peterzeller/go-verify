// Ported from the Gobra test regressions/features/arrays/array-type-simple2.gobra.

package pkg

func test1() {
	var a1 *[42]int
	_ = a1
	var a2 [42]*int
	_ = a2
}

const N = 12

func test2() {
	var a [N]int
	_ = a
}
