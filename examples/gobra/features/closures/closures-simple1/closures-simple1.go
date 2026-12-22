// Ported from the Gobra test regressions/features/closures/closures-simple1.gobra.

package closuresSimple1

func main() {
	x := 0
	c := func(n int) (m int) {
		x += n
		return x
	}
	r := c(10)
	assert(x == 10)
	assert(r == 10)
	r = c(5)
	assert(x == 15)
	assert(r == 15)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
