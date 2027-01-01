// Package ranges has loops over integers, arrays and maps.
package ranges

// Count does something n times.
func Count(n int) int {
	done := 0
	for range n {
		done++
	}
	return done
}

// Last assigns to a variable that exists before the loop.
func Last(xs []int) int {
	i := -1
	for i = range xs {
	}
	return i
}

// Zero changes the array behind a pointer.
func Zero(a *[8]int) {
	for i := range a {
		a[i] = 0
	}
}

// LargestKey visits the keys of a map, in any order.
func LargestKey(m map[uint]string) uint {
	largest := uint(0)
	for k := range m {
		if k > largest {
			largest = k
		}
	}
	return largest
}

// Contains can leave the loop early.
func Contains(m map[string]int, x int) bool {
	for _, v := range m {
		if v == x {
			return true
		}
	}
	return false
}

// Reset changes the entries of the map, but not its keys.
func Reset(m map[string]int) {
	for k := range m {
		m[k] = 0
	}
}
