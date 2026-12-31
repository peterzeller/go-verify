// Ported from the Gobra test regressions/features/sets/set-type-simple2.gobra.

package pkg

type Point struct {
	x int
	y int
}

// gobra-diff[code]: Gobra has `ghost var xs set[Point]`.
func foo() {

}
