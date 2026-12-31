// Ported from the Gobra test regressions/features/channels/multi-channel-simple1.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so send1 is capitalized here.

package pkg

import f "github.com/peterzeller/go-verify/examples/gobra/features/channels/foo"

type msg struct {
	payload int
}

func structChannel() {
	c := make(chan *msg, 1)
	go sendMsg(c)
	res, ok := <-c
	if ok {
		assert(res.payload == 1)
	}
}

func sendMsg(c chan *msg) {
	m := msg{1}
	assert((&m).payload == 1)
	c <- &m
}

// "c.SendChannel()" should work across packages, i.e. the mpredicate maps to the same Viper predicate independently of
// the occurrence in packages
func intChannel() {
	c := make(chan int)
	go f.Send1(c)
	res, ok := <-c
	if ok {
		assert(res == 1)
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
