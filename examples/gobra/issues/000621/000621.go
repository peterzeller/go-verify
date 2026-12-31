// Ported from the Gobra test regressions/issues/000621.gobra.

package pkg

type A struct {
	x [3]int
}

// gobra-diff[code]: added: `return (a.x)[0]`.
func f(a *A) int {
	return (a.x)[0]
}
