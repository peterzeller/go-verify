// Ported from the Gobra test regressions/features/arrays/array-index-simple8.gobra.

package pkg

func test1() {
	var a [4][3]int
	b := a[2]
	assert(b[1] == 0)
}

func test2() {
	var a [4][3]int
	b := a[2]
	assert(b[1] == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
