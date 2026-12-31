// Ported from the Gobra test regressions/features/no_semicolons/while1.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test(x int, y int) (z int) {
	for i := 0; i < x; i += 1 {
		z += y
	}
	return
}
