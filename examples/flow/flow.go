// Package flow demonstrates loop exits, multiple results and assignment order.
package flow

// Find stops at the first matching element.
func Find(xs []int, target int) (int, bool) {
	index := -1
	for i, x := range xs {
		if x != target {
			continue
		}
		index = i
		break
	}
	return index, index >= 0
}

func Contains(xs []int, target int) bool {
	_, found := Find(xs, target)
	return found
}

// FirstPositive returns len(xs) if the scan reaches the end.
func FirstPositive(xs []int) (index int, found bool) {
	for ; index < len(xs); index++ {
		if xs[index] <= 0 {
			continue
		}
		found = true
		break
	}
	return
}

type Pair struct{ X, Y int }

func Swap(p *Pair) (int, int) {
	p.X, p.Y = p.Y, p.X
	return p.X, p.Y
}

// Mark writes v at the original index, then sets the first slot to -1.
// When i is zero the second write wins.
func Mark(xs []int, i, v int) int {
	i, xs[i], xs[0] = 0, v, -1
	return xs[i]
}

// Repeat returns the indices of two equal elements, if any.
func Repeat(xs []int) (int, int, bool) {
	for i, current := range xs {
		for j, previous := range xs {
			if j >= i {
				break
			}
			if previous != current {
				continue
			}
			return j, i, true
		}
	}
	return -1, -1, false
}
