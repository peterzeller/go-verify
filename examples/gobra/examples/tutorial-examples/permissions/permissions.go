// Ported from the Gobra test regressions/examples/tutorial-examples/permissions.gobra.

package tutorial

type pair struct {
	left, right int
}

// incr requires permission to modify both fields
func (x *pair) incr(n int) {
	x.left += n
	x.right += n
}

func client1() {
	p := &pair{1, 2}
	p.incr(42)
	assert(p.left == 43)
}

func client2() {
	x := pair{1, 2}
	(&x).incr(42)
	assert(x.left == 43)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
