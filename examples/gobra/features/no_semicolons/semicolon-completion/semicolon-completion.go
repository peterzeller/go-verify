// Ported from the Gobra test regressions/features/no_semicolons/semicolon-completion.gobra.

package main

func test() {
	a := 1
	b := 2
	c := a + b
	d := a + b
	_ = d
	e := a + b
	_ = e
	f := a + b + c
	_ = f
	g := a + b
	_ = g
	h := a + b
	_ = h
	i := a + b + c
	_ = i
	j := a + b
	_ = j
	k := a + b
	_ = k
	l := a + b
	_ = l
	m := a + b
	_ = m
}

func main() {}
