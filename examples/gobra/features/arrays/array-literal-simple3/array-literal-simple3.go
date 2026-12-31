// Ported from the Gobra test regressions/features/arrays/array-literal-simple3.gobra.

package pkg

const ZERO = 0

const ONE = 1

const TWO = 2

const FORTYTWO = 42

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func test1() {
	a := [ONE]int{FORTYTWO}
	_ = a
}

func test2() {
	a := [ONE]int{ZERO: FORTYTWO}
	assert(len(a) == 1)
	assert(cap(a) == 1)
}

func test3() {
	a := [TWO]int{ONE: 12, ZERO: 24}
	assert(a == [2]int{24, 12})
}

func test4() {
	a := [ONE][ONE]int{[ONE]int{FORTYTWO}}
	assert(a[ZERO][ZERO] == FORTYTWO)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
