// Ported from the Gobra test regressions/features/no_semicolons/examples/tour/Test2.gobra.

package trivial

// gobra-diff[code]: the last `return` is added, because Go requires it.
func sum(n int) (e int) {
	assert(e == 0)
	for i := 1; i <= n; i++ {
		e = e + i
	}
	return
}

func infinite() {
	for {

	}
}

func shortStatement() {
	if s := sum(4); s == 10 {

	} else {
		assert(s != s)
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
