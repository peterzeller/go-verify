// Package appends adds several elements to a slice at once.
package appends

// Clone returns a copy of xs. The copy of an empty slice is nil.
func Clone(xs []int) []int {
	return append([]int(nil), xs...)
}

// Concat returns a new slice with the elements of xs and ys.
func Concat(xs, ys []int) []int {
	out := append([]int(nil), xs...)
	return append(out, ys...)
}

// Interval appends both ends of an interval.
func Interval(xs []int, low, high int) []int {
	return append(xs, low, high)
}

// Twice appends xs to itself. If there is room, the new elements stand in the
// same backing array as those that they are copied from.
func Twice(xs []int) []int {
	return append(xs, xs...)
}

// Line appends a text and the end of the line.
func Line(buf []byte, text string) []byte {
	buf = append(buf, text...)
	return append(buf, '\r', '\n')
}

// Edge is an edge of a graph.
type Edge struct{ From, To int }

// Ends returns the ends of all edges, two for each.
func Ends(edges []Edge) []int {
	var out []int
	for _, e := range edges {
		out = append(out, e.From, e.To)
	}
	return out
}
