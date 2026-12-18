// Package aliases shows how slice views share backing locations.
package aliases

// Overlap reads the same element through two overlapping subslices.
func Overlap(xs []int) int {
	middle := xs[1:3]
	tail := xs[2:]
	return middle[1] + tail[0]
}

// WriteThrough forms both views before the write. The tail sees the update.
func WriteThrough(xs []int, v int) int {
	alias := xs
	middle := alias[1:3]
	tail := xs[2:]
	middle[1] = v
	return tail[0]
}

// AppendInPlace needs read access to the prefix and just one writable slot.
func AppendInPlace(xs []int, v int) []int {
	return append(xs, v)
}
