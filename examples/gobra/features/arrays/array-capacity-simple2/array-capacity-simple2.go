// Ported from the Gobra test regressions/features/arrays/array-capacity-simple2.gobra.

package pkg

const N = 23

func foo() {
	var a [N]int
	assert(cap(a) == N)
	assert(cap(a) == 23)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
