// Ported from the Gobra test regressions/features/arrays/array-type-simple5.gobra.

package pkg

type Point struct {
	x int
	y int
}

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func foo() {
	var a [2]Point
	_ = a
}
