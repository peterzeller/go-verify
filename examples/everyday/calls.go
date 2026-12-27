package everyday

func positive(n int) bool { return n > 0 }

func digit(b byte) bool { return '0' <= b && b <= '9' }

// Number says whether a string starts with a digit.
func Number(s string) bool { return len(s) != 0 && digit(s[0]) }

// Either calls positive on b only if a isn't positive.
func Either(a, b int) bool {
	ok := positive(a) || positive(b)
	return ok
}

// Between nests both operators.
func Between(xs []int, i int) bool {
	return i >= 0 && i < len(xs) && (positive(xs[i]) || xs[i] == -1 && positive(i))
}

// Both passes a short-circuit operand to a call.
func Both(a, b int) bool { return same(a > 1 && positive(b), !(a == 0 || positive(b))) }

func same(a, b bool) bool { return a == b }

// Search reports whether a number after the first one is positive.
func Search(xs []int) bool {
	found := false
	for i := 0; i < len(xs) && !found; i++ {
		found = i > 0 && positive(xs[i])
	}
	return found
}
