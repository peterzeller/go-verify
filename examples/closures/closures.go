// Package closures shows contracts for function literals.
package closures

// Total changes a variable of the enclosing function.
func Total(a, b int) int {
	total := 0
	add := func(x int) (now int) {
		total += x
		return total
	}
	add(a)
	return add(b)
}

type Counter struct{ N, Calls int }

// Bump changes memory that a captured pointer refers to.
func Bump(c *Counter, by int) {
	bump := func() {
		c.N += by
		c.Calls++
	}
	bump()
	bump()
}

// Factorial calls itself through the variable that holds it.
func Factorial(n int) int {
	var fact func(int) int
	fact = func(n int) int {
		if n <= 0 {
			return 1
		}
		return n * fact(n-1)
	}
	return fact(n)
}

// Above calls a literal in a loop. The literal changes a named result.
func Above(xs []int, limit int) (all bool) {
	all = true
	check := func(x int) {
		if x <= limit {
			all = false
		}
	}
	for _, x := range xs {
		check(x)
	}
	return all
}

// Last gives each iteration a literal that keeps the loop variable.
func Last(xs []int) int {
	last := -1
	for i := 0; i < len(xs); i++ {
		get := func() int { return i }
		last = get()
	}
	return last
}

// Nested has a literal in a literal and one without a name.
func Nested(a, b int) int {
	twice := func(x int) int {
		plus := func(y int) int { return x + y + b }
		return plus(x)
	}
	return func(y int) int { return a - y }(twice(b))
}

// Adder returns a function. A caller can only compare it with nil.
func Adder(a int) func(int) int {
	return func(b int) int { return a + b }
}
