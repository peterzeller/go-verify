// Ported from the Gobra test regressions/features/no_semicolons/while1.gobra.

package pkg

func test(x int, y int) (z int) {
	for i := 0; i < x; i += 1 {
		z += y
	}
	return
}
