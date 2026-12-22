// Ported from the Gobra test regressions/features/fractional_permissions/fields/simple3.gobra.

package pkg

type cell struct {
	val int
}

const dividend = 1

const divisor = 1

func exprPerm(x *cell) {
	assert(x.val == 42)
	x.val = 0
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
