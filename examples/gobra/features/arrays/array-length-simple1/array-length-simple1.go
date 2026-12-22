// Ported from the Gobra test regressions/features/arrays/array-length-simple1.gobra.

package pkg

func test1() {
	var a [12]int
	assert(len(a) == 12)
}

func test2(a [12]int, b [42]bool, c [6]int) {
	assert(len(a) == 12)
	assert(len(b) == 42)
	assert(len(c) != 2)
}

func test3(a [42]int) {
	assert(false)
}

func test4() {
	var a [12]int
	assert(len(a) == 12)
}

func test5(a [12]int, b [42]bool, c [6]int) {
	assert(len(a) == 12)
	assert(len(b) == 42)
	assert(len(c) != 2)
}

func test6(a [42]int) {
	assert(false)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
