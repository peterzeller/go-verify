// Ported from the Gobra test regressions/issues/000883.gobra.

package issue000883

func test1(x int) {
	assert(x >= 0)
}

func test2(x *int) {
	panic("abstract: the Gobra test assumes this contract")
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
