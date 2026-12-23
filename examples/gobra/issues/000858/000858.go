// Ported from the Gobra test regressions/issues/000858.gobra.

package p

func t0() {
	n := 5 % 3
	assert(n == 2)
	d := 5 / 3
	assert(d == 1)
}

func t1() {
	n := (-5) % 3
	assert(n == -2)
	d := (-5) / 3
	assert(d == -1)
}

func t2() {
	n := 5 % (-3)
	assert(n == 2)
	d := 5 / (-3)
	assert(d == -1)
}

func t3() {
	n := (-5) % (-3)
	assert(n == (-2))
	d := (-5) / (-3)
	assert(d == 1)
}

// tests for constant evaluation
const d1 = 5 / 3

const n1 = 5 % 3

const d2 = (-5) / 3

const n2 = (-5) % 3

const d3 = 5 / (-3)

const n3 = 5 % (-3)

const d4 = (-5) / (-3)

const n4 = (-5) % (-3)

func t4() {
	assert(d1 == 1)
	assert(n1 == 2)
	assert(d2 == -1)
	assert(n2 == -2)
	assert(d3 == -1)
	assert(n3 == 2)
	assert(d4 == 1)
	assert(n4 == -2)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
