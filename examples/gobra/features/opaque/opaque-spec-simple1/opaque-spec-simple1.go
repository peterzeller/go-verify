// Ported from the Gobra test regressions/features/opaque/opaque-spec-simple1.gobra.

package pkg

func foo(x int) (res bool) {
	panic("abstract: the Gobra test assumes this contract")
}

func bar() {
	t := foo(3)
	_ = t
}
