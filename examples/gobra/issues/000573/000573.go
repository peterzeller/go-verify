// Ported from the Gobra test regressions/issues/000573.go.

package main

type X int

func (s X) f() {
	x := func() {
		return
	}
	_ = x
}

func main() {}
