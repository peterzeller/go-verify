// Ported from the Gobra test regressions/issues/000621.gobra.

package pkg

type A struct {
	x [3]int
}

func f(a *A) int {
	return (a.x)[0]
}
