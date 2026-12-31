// Ported from the Gobra test regressions/features/arrays/array-type-simple2.gobra.

package pkg

// gobra-diff[code]: `_ = a1`, `_ = a2` are added, because Go rejects unused variables.
func test1() {
	var a1 *[42]int
	_ = a1
	var a2 [42]*int
	_ = a2
}

const N = 12

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func test2() {
	var a [N]int
	_ = a
}
