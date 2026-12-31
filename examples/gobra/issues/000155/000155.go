// Ported from the Gobra test regressions/issues/000155.gobra.

package pkg

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func ex1() {
	i := 5
	x, _ := 1, i
	_ = x
}

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func ex2() {
	i := 5
	var x int
	_ = x
	x, _ = 1, i
}
