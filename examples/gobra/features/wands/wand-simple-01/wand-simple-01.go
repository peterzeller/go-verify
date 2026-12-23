// Ported from the Gobra test regressions/features/wands/wand-simple-01.gobra.

package wands

func ret() (res *int) {
	x := 1
	assert(*(&x) > 0)
	return &x
}

func app(x *int) {

}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
