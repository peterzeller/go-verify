// Ported from the Gobra test regressions/examples/tutorial-examples/channels.gobra.

package tutorial

func incChannel(c chan *int) {
	res, ok := <-c
	if ok {
		// we now have write access after unfolding the invariant:
		*res = *res + 1
		// fold the invariant and send pointer and permission back:
		assert(*res > 0)
		c <- res
	}
}

func clientChannel() {
	var c = make(chan *int)
	var x int = 42
	var p *int = &x
	go incChannel(c)
	assert(*p == 42)
	assert(*p > 0)
	c <- p
	res, ok := <-c
	if ok {
		assert(*res > 0)
		// we have regained write access:
		*res = 1
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
