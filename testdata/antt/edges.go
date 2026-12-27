// Package edges has small functions that show where the antt model could
// differ from the Lean model.
package edges

// Length uses one of two definitions whose names differ by a suffix.
func Length(xs []int) int {
	return len(xs)
}

// Replaced stores a key twice in a new map.
func Replaced(k, other int) (size, value int, has bool, none int, found bool) {
	m := make(map[int]int)
	m[k] = 1
	m[k] = 0
	value, has = m[k]
	none, found = m[other]
	return len(m), value, has, none, found
}

// Copied appends to a slice that it may only read, so append must copy.
func Copied(xs []int, x int) []int {
	return append(xs, x)
}
