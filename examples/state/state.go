// Package state shows contracts for package variables and init functions.
package state

// next is the number that Next returns, which starts after the reserved ones.
var next = reserved + 1

var reserved = twice(5)

// squares holds the squares of small numbers.
var squares [8]int

func twice(x int) int { return x + x }

func init() {
	for i := 0; i < len(squares); i++ {
		squares[i] = i * i
	}
}

func init() {
	Next() // skips a number
}

// Next returns a new number for each call.
func Next() int {
	n := next
	next++
	return n
}

// Pair returns two different numbers.
func Pair() (int, int) {
	a := Next()
	b := Next()
	return a, b
}

// Square looks up a square.
func Square(x int) int {
	return squares[x]
}

// Skip changes the variable through a pointer.
func Skip(n int) {
	advance(&next, n)
}

func advance(p *int, n int) {
	*p += n
}

// Issue returns a function that hands out numbers.
func Issue() int {
	take := func() int { return Next() }
	take()
	return take()
}
