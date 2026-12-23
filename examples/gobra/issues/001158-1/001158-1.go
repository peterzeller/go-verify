// Ported from the Gobra test regressions/issues/001158-1.gobra.

package issue001158

// Regression test for https://github.com/viperproject/gobra/issues/1158, for untyped constants.
// Untyped constant expressions take their type from their position. Since equal expressions are structurally
// equal, the second expression below used to get the type of the first position, i.e., `int` instead of
// `uint8` or `perm`.
func returnSameConstants() (a int, b uint8) {
	return 1, 1
}

func assignSameConstants() {
	var a int
	var b uint8
	a, b = 1, 1
	assert(a == 1)
	assert(b == 1)
}

// `n` is declared and gets the default type `int`, whereas `b` is reused and has type `uint8`
func shortVarDeclSameConstants() {
	var b uint8
	n, b := 1, 1
	assert(n == 1)
	assert(b == 1)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
