// Ported from the Gobra test regressions/issues/000573.go.

package main

type X int

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func (s X) f() {
	x := func() {
		return
	}
	_ = x
}

func main() {}
