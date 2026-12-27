package everyday

type Pair struct {
	Key   string
	Value int
}

// Primes lists the first primes.
func Primes() []int { return []int{2, 3, 5, 7} }

// Third reads an element of a literal.
func Third(a, b, c int) int {
	xs := []int{a, b, c}
	xs[0] = 0
	return xs[2]
}

// Sparse has zero values between the listed elements.
func Sparse() []int { return []int{3: 1, 0: 9} }

// Empty returns a slice without elements that isn't nil.
func Empty() []string { return []string{} }

// Pairs has elements without their type.
func Pairs(n int) []Pair { return []Pair{{"zero", 0}, {Key: "n", Value: n}} }

// Pointers allocates each element.
func Pointers(n int) []*Pair { return []*Pair{{"a", n}, nil} }

// Max loops over a literal.
func Max(a, b, c int) int {
	best := a
	for _, x := range []int{b, c} {
		if x > best {
			best = x
		}
	}
	return best
}

// Rows is a matrix.
func Rows(x int) int {
	m := [][]int{{x, 1}, {2, x + 1}}
	m[0][1] = 5
	return m[1][1]
}

// Tail slices an array that starts with a literal.
func Tail(x int) []int {
	xs := [...]int{4: 7, 0: x}
	xs[1]++
	return xs[1:]
}

// Window reads the same elements through an array and a slice of it.
func Window() int {
	powers := [6]int{1, 2, 4, 8, 16, 32}
	window := powers[2:]
	return window[1]
}
