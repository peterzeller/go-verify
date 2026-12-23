// Ported from the Gobra test regressions/features/channels/channel-simple8.gobra.

package pkg

func testIsChannelPredicateIsIndependantOfAddressability() {
	var c1 = make(chan int)
	var c2 = make(chan int)
	// testCall can be called with both channels:
	testCall1(c1)
	testCall1(c2)
	testCall2(c1)
	testCall2(c2)
}

func testCall1(c chan int) {
	panic("abstract: the Gobra test assumes this contract")
}

func testCall2(c chan int) {
	panic("abstract: the Gobra test assumes this contract")
}
