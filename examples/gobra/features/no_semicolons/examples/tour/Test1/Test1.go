// Ported from the Gobra test regressions/features/no_semicolons/examples/tour/Test1.gobra.

package trivial

// gobra-diff[code]: the last `return` is added, because Go requires it.
func max(x int, y int) (r int) {
	if x < y {
		r = y
	} else {
		r = x
	}
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func sort(x int, y int) (s int, l int) {
	if x < y {
		s = x
		l = y
	} else {
		s = y
		l = x
	}
	return
}

func client1() {
	var a, b = 5, 7
	r := max(a, b)
	assert(r == 7)
}

/*
	uint is not supported yet

func type1(a uint) {
assert 0 <= a;
};
*/
func init() {
	var a int
	assert(a == 0)
	var b bool
	assert(b == false)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
