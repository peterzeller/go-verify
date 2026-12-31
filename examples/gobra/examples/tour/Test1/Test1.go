// Ported from the Gobra test regressions/examples/tour/Test1.gobra.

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
	var s, l int
	s, l = sort(a, b)
	assert(s == 5)
	assert(l == 7)
}

const five, seven = 5, 7

func client2() {
	r := max(five, seven)
	assert(r == 7)
}

func type1(a uint) {

}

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
