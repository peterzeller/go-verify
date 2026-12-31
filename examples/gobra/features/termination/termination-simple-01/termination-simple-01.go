// Ported from the Gobra test regressions/features/termination/termination-simple-01.gobra.

package termination

func factorial(n int) int {
	if n == 0 {
		return 1
	} else {
		return n * factorial(n-1)
	}
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func ack(m int, n int) (result int) {
	if m == 0 {
		return n + 1
	} else {
		if n == 0 {
			ack(m-1, 1)
		} else {
			ack(m-1, ack(m, n-1))
		}
	}
	return
}

func facade(i int) int {
	return compute(i, 0)
}

func compute(i int, j int) int {
	return i + j
}

func collatz(n int) int {
	if n == 1 {
		return n
	} else {
		if n%2 == 0 {
			return collatz(n / 2)
		} else {
			return collatz(3*n + 1)
		}
	}
}

func is_even(x int) bool {
	if x == 0 {
		return true
	} else {
		return is_odd(x - 1)
	}
}

func is_odd(y int) bool {
	if y == 0 {
		return false
	} else {
		return is_even(y - 1)
	}
}

func sign(x int) int {
	if x == 0 {
		return sign(x)
	} else if 1 < x {
		return sign(x - 1)
	} else if x < -1 {
		return sign(x + 1)
	} else {
		return x
	}
}

func sum(n int) (res int) {
	res = 0
	for i := 0; i <= n; i++ {
		res = res + i
	}
	return res
}

func test2(n int) int {
	if n > 0 {
		return test2(n - 1)
	} else {
		return n
	}
}

func fib(n int) int {
	if n == 0 {
		return 0
	} else if n == 1 {
		return 1
	} else {
		return fib(n-1) + fib(n-2)
	}
}

type list struct {
	next  *list
	value int
}

func length(x *list) int {
	if x.next == nil {
		return 1
	} else {
		var y int = 1 + length(x.next)
		return y
	}
}

// gobra-diff[code]: Gobra has `return n == 0? 1 : n * factorialPure(n-1)`; Go has no `? :`.
func factorialPure(n int) int {
	if n == 0 {
		return 1
	}
	return n * factorialPure(n-1)
}

// gobra-diff[code]: Gobra has `return m == 0? n + 1: n == 0 ? ackPure(m-1, 1) : ackPure(m-1, ackPure(m, n-1))`; Go has no `? :`.
func ackPure(m int, n int) (result int) {
	if m == 0 {
		return n + 1
	}
	if n == 0 {
		return ackPure(m-1, 1)
	}
	return ackPure(m-1, ackPure(m, n-1))
}

// gobra-diff[code]: Gobra has `return len(s) == 0? 0 : 1 + SumPure(s[:len(s)-1])`; Go has no `? :`.
func SumPure(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return 1 + SumPure(s[:len(s)-1])
}
