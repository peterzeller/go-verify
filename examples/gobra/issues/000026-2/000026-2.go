// Ported from the Gobra test regressions/issues/000026-2.gobra.

package main

type List struct {
	val  int
	next *List
}

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func test(l *List) {
	x := l.next.val
	_ = x
}

func main() {}
