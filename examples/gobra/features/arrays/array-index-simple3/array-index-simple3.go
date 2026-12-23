// Ported from the Gobra test regressions/features/arrays/array-index-simple3.gobra.

package pkg

func test1(a [4]int) {
	a[3] = 42
}

func test2() {
	var a [4]int
	a[3] = 12
	test1(a)
	assert(a[3] == 12)
	test1(a)
}

func test3(a [2]int, b [2]int) {
	assert(a[1] == b[1])
	a[0] = 12
	b[0] = 24
}

func test4() {
	var a [2]int
	var b [2]int
	test3(a, b)
	assert(a[0] == 0)
	assert(b[0] == 0)
	a[1] = 12
	assert(a[1] != b[1])
	assert(a != b)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
