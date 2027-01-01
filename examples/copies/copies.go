// Package copies copies elements between slices and strings.
package copies

// Fill copies as many elements as both slices have.
func Fill(dst, src []int) int { return copy(dst, src) }

// Shift copies between overlapping parts of one slice.
func Shift(xs []int) { copy(xs[1:], xs) }

func Clone(xs []string) []string {
	out := make([]string, len(xs))
	copy(out, xs)
	return out
}

func Bytes(s string) []byte { return []byte(s) }

// Overwrite copies from a string.
func Overwrite(b []byte, s string) int { return copy(b, s) }

// Window leaves no spare capacity, so an append to it can't reach xs[3].
func Window(xs []int) []int { return xs[1:3:3] }
