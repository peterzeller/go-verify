// Package labels leaves more than one statement with break and continue.
package labels

// Indent returns the number of spaces and tabs at the start of a line.
func Indent(line []byte) int {
	n := 0
scan:
	for _, c := range line {
		switch c {
		case ' ', '\t':
			n++
		default:
			break scan
		}
	}
	return n
}

// FirstNew returns the index of the first element of xs that isn't in old,
// or -1.
func FirstNew(xs, old []int) int {
next:
	for i, x := range xs {
		for _, y := range old {
			if x == y {
				continue next
			}
		}
		return i
	}
	return -1
}

// Pair finds two positions whose elements add up to sum.
func Pair(xs []int, sum int) (i, j int, ok bool) {
search:
	for i = 0; i < len(xs); i++ {
		for j = i + 1; j < len(xs); j++ {
			if xs[i]+xs[j] == sum {
				ok = true
				break search
			}
		}
	}
	return i, j, ok
}
