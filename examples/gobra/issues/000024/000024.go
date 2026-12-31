// Ported from the Gobra test regressions/issues/000024.gobra.

package main

type Cell struct {
	a int
	b int
}

func test1(c Cell) {
	q := c
	x := q.a
	p := &(q.a)
	*p = x + 1
	y := q.a
	assert(x != y)
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test2() (c Cell) {
	q := c
	x := q.a
	p := &(q.a)
	*p = x + 1
	y := q.a
	assert(x != y)
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
