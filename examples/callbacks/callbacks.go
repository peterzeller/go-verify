// Package callbacks calls functions that it gets as parameters.
package callbacks

// Map replaces each element by f of it.
func Map(xs []int, f func(int) int) {
	for i := range xs {
		xs[i] = f(xs[i])
	}
}

// Shift adds n to each element. The function literal captures n.
func Shift(xs []int, n int) {
	Map(xs, func(x int) int { return x + n })
}

func double(x int) int { return 2 * x }

// Double passes a declared function.
func Double(xs []int) { Map(xs, double) }

// Compose returns a function that calls two others.
func Compose(f, g func(int) int) func(int) int {
	return func(x int) int { return g(f(x)) }
}

// Least finds the index of an element that no other one is less than.
func Least(xs []int, less func(int, int) bool) int {
	m := 0
	for i := range xs {
		if less(xs[i], xs[m]) {
			m = i
		}
	}
	return m
}

// Largest finds the index of a maximum.
func Largest(xs []int) int {
	return Least(xs, func(a, b int) bool { return a > b })
}

// Each calls visit for each element.
func Each(xs []int, visit func(int)) {
	for _, x := range xs {
		visit(x)
	}
}

// Sum passes a function that changes a variable of its caller.
func Sum(xs []int) int {
	total := 0
	Each(xs, func(x int) { total += x })
	return total
}

// Counter returns a function that owns its variable.
func Counter(start int) func() int {
	n := start
	return func() int {
		n++
		return n
	}
}

// Three calls a function that it got from another one.
func Three() int {
	next := Counter(0)
	next()
	next()
	return next()
}
