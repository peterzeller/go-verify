// Ported from the Gobra test regressions/issues/000489.gobra.

package main

type T struct {
	f [1]int
}

func (t *T) foo() {
	assert(t.f[0] == 0)
	assert(t.f[0] == 0)
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
