// Ported from the Gobra test regressions/features/purefuncs/sum_struct.gobra.

package pkg

type tripleInt struct {
	a int
	b int
	c int
}

func test(t tripleInt) (res int) {
	return t.a + t.b + t.c
}

func client(a int, b int, c int, i int) {
	assert(test(tripleInt{a: a, b: b, c: c}) == a+b+c)
	assert(test(tripleInt{a, b, c}) == test(tripleInt{a, b + i, c - i}))
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
