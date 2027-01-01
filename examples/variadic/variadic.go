// Package variadic shows functions with a variable number of arguments.
package variadic

// Max returns the largest argument. Inside Max, more is a slice.
func Max(x int, more ...int) int {
	for _, y := range more {
		if y > x {
			x = y
		}
	}
	return x
}

// Highest passes two more arguments. Go puts them into a new slice.
func Highest(a, b, c int) int { return Max(a, b, c) }

// Largest passes its own slice.
func Largest(xs []int) int { return Max(0, xs...) }

// Clear changes its arguments.
func Clear(xs ...int) {
	for i := range xs {
		xs[i] = 0
	}
}

// Wipe changes the caller's slice, because xs... passes it on. Clear(n) gets
// a copy of n.
func Wipe(xs []int, n int) int {
	Clear(xs...)
	Clear(n)
	return n
}

// First returns nil without any arguments.
func First(values ...any) any {
	if len(values) == 0 {
		return nil
	}
	return values[0]
}

func Mixed() (any, any) { return First(), First(7, "seven", nil) }

func pair() (int, int) { return 3, 8 }

// Spread passes all results of a call.
func Spread() int { return Max(pair()) }

type Log struct{ lines int }

// Add is a variadic method.
func (l *Log) Add(lines ...string) { l.lines += len(lines) }

func (l *Log) Session(name string) {
	defer l.Add("bye", name)
	l.Add("hello", name)
}
