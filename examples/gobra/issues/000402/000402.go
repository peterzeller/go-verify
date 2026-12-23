// Ported from the Gobra test regressions/issues/000402.gobra.

package pkg

type S struct {
	b []int
}

func check(s S) bool {
	return s.b == nil
}
