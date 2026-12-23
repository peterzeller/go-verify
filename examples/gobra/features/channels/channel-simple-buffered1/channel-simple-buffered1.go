// Ported from the Gobra test regressions/features/channels/channel-simple-buffered1.gobra.

package pkg

func main() {
	c := make(chan int, 1)
	go foo(1, c)
	res, ok := <-c
	if ok {
		assert(res == 1)
	}
}

func foo(v int, c chan int) {
	assert(v == 1)
	c <- v
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
