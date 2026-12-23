// Ported from the Gobra test regressions/issues/000312.gobra.

package pkg

type A struct{}

type I interface {
	C() (res int)
}

func (a *A) C() (res int) {
	res = 42
	return
}

func client(a *A) {
	var i I = a
	res := i.C()
	assert(res == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
