// Ported from the Gobra test regressions/issues/000097-2.gobra.

package pkg

type intPair struct {
	a int
	b int
}

type intPairWrapper struct {
	p intPair
}

func test(t intPairWrapper) (res int) {
	return t.p.a
}
