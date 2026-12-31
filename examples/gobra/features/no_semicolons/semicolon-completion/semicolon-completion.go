// Ported from the Gobra test regressions/features/no_semicolons/semicolon-completion.gobra.

package main

// gobra-diff[code]: `_ = d`, `_ = e`, `_ = f`, `_ = g`, `_ = h`, `_ = i`, `_ = j`, `_ = k`, `_ = l`, `_ = m` are added, because Go rejects unused variables.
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
