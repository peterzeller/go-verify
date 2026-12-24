// Package contents shows contracts about whole collections. Its contracts
// state each result as a sequence, set, multiset or dictionary.
package contents

// Put stores one element.
func Put(xs []int, i, v int) {
	xs[i] = v
}

// Swap exchanges two elements.
func Swap(xs []int, i, j int) {
	xs[i], xs[j] = xs[j], xs[i]
}

// Contains searches for an element.
func Contains(xs []int, x int) bool {
	for i := 0; i < len(xs); i++ {
		if xs[i] == x {
			return true
		}
	}
	return false
}

// IndexByte finds the first occurrence of a byte.
func IndexByte(s string, c byte) int {
	for i := 0; i < len(s); i++ {
		if s[i] == c {
			return i
		}
	}
	return len(s)
}

// Append adds one element in the spare capacity or in a copy.
func Append(xs []int, x int) []int {
	return append(xs, x)
}

// Count records one more occurrence of a word.
func Count(counts map[string]int, word string) {
	counts[word]++
}

// Remember adds a word that is missing.
func Remember(counts map[string]int, word string) {
	if _, ok := counts[word]; !ok {
		counts[word] = 0
	}
}

// Clamp replaces negative elements by zero.
func Clamp(xs []int) {
	for i := 0; i < len(xs); i++ {
		if xs[i] < 0 {
			xs[i] = 0
		}
	}
}
