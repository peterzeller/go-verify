// Ported from the Gobra test regressions/issues/000021.gobra.

package pkg

type Point struct {
	x int
	y int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func Origin() (r Point) {
	r = Point{0, 0}
	return
}

func init1() {
	a := Point{y: 5}
	assert(a.x == 0)
	assert(a.y == 5)
	b := Point{}
	assert(b.x == 0)
	assert(b.y == 0)
}

type Cell struct {
	val int
}

type Pair struct {
	left, right Cell
}

func init2() {
	a := Pair{right: Cell{1}}
	assert(a.left == Cell{0})
	assert(a.right == Cell{1})
	b := Pair{}
	assert(b.left == Cell{0})
	assert(b.right == Cell{0})
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
