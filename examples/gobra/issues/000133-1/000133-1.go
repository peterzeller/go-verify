// Ported from the Gobra test regressions/issues/000133-1.gobra.

package pkg

// gobra-diff[code]: `_ = z` is added, because Go rejects unused variables.
func m() {
	var w T1 = T1{x: 1, y: 2}
	var z T1 = (struct {
		x int
		y uint32
	})(w)
	_ = z
}

type T1 struct {
	x int
	y uint32
}
