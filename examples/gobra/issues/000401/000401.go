// Ported from the Gobra test regressions/issues/000401.gobra.

package pkg

type S struct {
	m map[int]int
}

func f(s S) int {
	return (s.m)[0]
}
