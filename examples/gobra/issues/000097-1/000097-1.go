// Ported from the Gobra test regressions/issues/000097-1.gobra.

package pkg

type intPair struct {
	a int
	b int
}

func test(t intPair) (res int) {
	return t.a + t.b
}
