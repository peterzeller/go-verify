// Ported from the Gobra test regressions/features/arrays/array-length-simple2.gobra.

package pkg

const N = 42

func foo() {
	var a [N]int
	assert(len(a) == N)
	assert(len(a) == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
