// Ported from the Gobra test regressions/issues/000475-3.gobra.

package main

type A struct {
	F int
}

type B struct {
	As []A
}

func (a *A) get_f() int {
	return a.F
}

func (b *B) sum() int {
	first := b.As[0]
	second := b.As[1]
	return first.get_f() + second.get_f()
}

func main() {}
