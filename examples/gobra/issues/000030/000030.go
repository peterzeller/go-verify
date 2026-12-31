// Ported from the Gobra test regressions/issues/000030.gobra.

package pkg

type Cell struct {
	val int
}

func f(c Cell) Cell {
	return c
}

// gobra-diff[code]: `_ = d` is added, because Go rejects unused variables.
func g(c Cell) {
	d := f(c)
	_ = d
}
