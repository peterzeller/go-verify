// Ported from the Gobra test regressions/features/arrays/array-index-simple2.gobra.

package pkg

func test1() {
	var a [3][2]int
	assert(len(a) == 3)
	assert(cap(a) == 3)
	assert(len(a[2]) == 2)
	assert(cap(a[2]) == 2)
}

func test2(a [2][3]int) {
	b := a
	c := b
	d := c
	assert(d[1][2] == 1+2)
}

func test3() {
	var a [2]int
	b := a
	assert(a == b)
	b[1] = 42
	assert(a[1] != b[1])
	assert(a != b)
}

func test4(a [2][3]int) {
	assert(a[0] == [...]int{0, 0, 0})
	assert(a[1] == [...]int{0, 0, 0})
	assert(a == [2][3]int{a[0], a[1]})
	var b [2][3]int
	assert(b[0] == [...]int{0, 0, 0})
	assert(b[1] == [...]int{0, 0, 0})
	assert(b == [2][3]int{b[0], b[1]})
	assert(a == b)
	b[0][2] = 24
	assert(a[0][2] != b[0][2])
	assert(a != b)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
