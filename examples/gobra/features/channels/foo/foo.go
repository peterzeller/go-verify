// Ported from the Gobra test regressions/features/channels/foo/foo.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so send1 is capitalized here.

package bar

func Send1(c chan<- int) {
	v := 1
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
