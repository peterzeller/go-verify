// Ported from the Gobra test regressions/features/arrays/array-type-simple5.gobra.

package pkg

type Point struct {
	x int
	y int
}

func foo() {
	var a [2]Point
	_ = a
}
