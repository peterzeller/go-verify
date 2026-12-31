// Ported from the Gobra test regressions/features/closures/closures-termination.gobra.

package closuresTermination

func test1() {
	var c func(int) int
	c = func(n int) int {
		if n == 0 {
			return 1
		} else {
			return n * c(n-1)
		}
	}
}

// gobra-diff[code]: the `panic` is added, because the Gobra test has no `return`.
func test2() {
	var c func(int, int) int
	c = func(m int, n int) (result int) {
		if m == 0 {
			return n + 1
		} else {
			if n == 0 {
				c(m-1, 1)
			} else {
				c(m-1, c(m, n-1))
			}
		}
		panic("no return in the Gobra test")
	}
}

// gobra-diff[code]: `_ = f` is added, because Go rejects unused variables.
func test3() {
	f := func(i int) int {
		c := func(i int, j int) int {
			return i + j
		}
		return c(i, 0)
	}
	_ = f
}

func test4() {
	var c func(int) int
	c = func(n int) int {
		if n == 1 {
			return n
		} else {
			if n%2 == 0 {
				return c(n / 2)
			} else {
				return c(3*n + 1)
			}
		}
	}
}
