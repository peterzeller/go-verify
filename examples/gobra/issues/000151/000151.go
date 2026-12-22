// Ported from the Gobra test regressions/issues/000151.gobra.

package main

type G *struct {
	i int
}

func changeI(g G, i int) {
	g.i = i
}

func main() {}
