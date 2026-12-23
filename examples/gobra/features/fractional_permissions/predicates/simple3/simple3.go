// Ported from the Gobra test regressions/features/fractional_permissions/predicates/simple3.gobra.

package pkg

const dividend = 1

const divisor = 1

func exprPerm(x *int) {
	assert(*x == 42)
	*x = 0
	assert(*x == 0)
	*x = 42
	assert(*x == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
