// Ported from the Gobra test regressions/features/closures/closures-recursion1-simple.gobra.

package closuresRecursion1Simple

// gobra-diff[code]: Gobra has `return n == 0 ? 1 : n * fact(n-1)`; Go has no `? :`.
func fact(n int) int {
	if n == 0 {
		return 1
	}
	return n * fact(n-1)
}

func main() {
	var c func(int) int
	c = func(n int) (r int) {
		if n == 0 {
			return 1
		} else {
			return n * c(n-1)
		}
	}
	assert(fact(0) == 1)
	assert(fact(1) == 1)
	assert(fact(2) == 2)
	assert(fact(3) == 6)
	assert(fact(4) == 24)
	assert(fact(5) == 120)
	r := c(5)
	assert(r == 120)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
