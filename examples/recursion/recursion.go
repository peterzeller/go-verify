// Package recursion has contracts that use recursive definitions.
package recursion

// Sum adds all elements and wraps around on overflow.
func Sum(xs []int) int {
	total := 0
	for _, x := range xs {
		total += x
	}
	return total
}

// Count counts the elements that are equal to v.
func Count(xs []int, v int) int {
	n := 0
	for _, x := range xs {
		if x == v {
			n++
		}
	}
	return n
}

// CountBoth counts the elements of two slices that are equal to v.
func CountBoth(xs, ys []int, v int) int { return Count(xs, v) + Count(ys, v) }

// Triangle adds the numbers up to n.
func Triangle(n int) int {
	total := 0
	for i := 0; i < n; i++ {
		total += i + 1
	}
	return total
}
