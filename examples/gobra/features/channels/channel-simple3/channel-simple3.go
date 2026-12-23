// Ported from the Gobra test regressions/features/channels/channel-simple3.gobra.

package pkg

func uninitializedChannelIsNil() {
	var c1 chan int
	var c2 chan<- int
	var c3 <-chan int
	assert(c1 == nil)
	assert(c2 == nil)
	assert(c3 == nil)
	assert(c1 == c2)
	assert(c1 == c3)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
