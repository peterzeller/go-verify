// Ported from the Gobra test regressions/features/opaque/opaque-spec-simple1.gobra.

package pkg

func foo(x int) (res bool) {
	panic("abstract: the Gobra test assumes this contract")
}

// gobra-diff[code]: `_ = t` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `t := reveal foo(3)`.
func bar() {
	t := foo(3)
	_ = t
}
