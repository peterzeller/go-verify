// Ported from the Gobra test regressions/features/channels/channel-simple6.gobra.

package pkg

func main() {
	// make channel
	c := make(chan int)
	var x int = 0
	var p *int = &x
	// start a separate thread to send a value back to us
	go foo(1, c, p)
	res, ok := <-c
	assert(!(!ok) || res == 0)
	// first receive should succeed (but we cannot prove it)
	if ok {
		assert(res == 1)
	}
	res, ok = <-c
	assert(!(!ok) || res == 0)
	// second receive should definitely fail (but we cannot prove it)
	if !ok {
		// do something with p:
		*p = 42
	}
}

// gobra-diff[code]: Gobra has `close(c, 1, 2 , someLocation{p})`.
func foo(v int, c chan int, p *int) {
	// send something to main:
	assert(v == 1)
	c <- v
	*p = 1234
	close(c)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
