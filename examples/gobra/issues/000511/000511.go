// Ported from the Gobra test regressions/issues/000511.gobra.

package issues

func incF(x *int) (res bool) {
	*x += 1
	return false
}

func clientAnd1() {
	x := 1
	if incF(&x) && incT(&x) {
		assert(false)
	}
	assert(x == 2)
}

func clientAnd2() {
	x := 1
	if incT(&x) && incT(&x) {

	}
	assert(x == 3)
}

func incT(x *int) (res bool) {
	*x += 1
	return true
}

func clientOr1() {
	x := 1
	if incT(&x) || incT(&x) {

	}
	assert(x == 2)
}

func clientOr2() {
	x := 1
	if incF(&x) || incT(&x) {

	}
	assert(x == 3)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
