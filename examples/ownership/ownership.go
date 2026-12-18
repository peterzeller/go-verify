// Package ownership demonstrates moving and borrowing private Go slices.
package ownership

type Buffer struct{ Items []int }

func Push(xs []int, x int) []int {
	return append(xs, x)
}

// Collect transfers the field to Push and stores its result on every iteration.
func Collect(xs []int) []int {
	var b Buffer
	for _, x := range xs {
		b.Items = Push(b.Items, x)
	}
	return b.Items
}

// Pair grows from zero capacity, moves the buffer and grows it again.
func Pair(x, y int) []int {
	var b Buffer
	b.Items = Push(b.Items, x)
	items := b.Items
	items = Push(items, y)
	return items
}

// Reuse reserves a slot and transfers the resulting slice back into the field.
func Reuse(x, y int) []int {
	var b Buffer
	b.Items = make([]int, 1, 2)
	b.Items[0] = x
	b.Items = Push(b.Items, y)
	return b.Items
}

func First(xs []int) int { return xs[0] }

func SetFirst(xs []int, x int) { xs[0] = x }

// ReadThenWrite lends the field to First, then changes the same backing.
func ReadThenWrite(x, y int) (int, int) {
	var b Buffer
	b.Items = make([]int, 1, 2)
	b.Items[0] = x
	first := First(b.Items)
	SetFirst(b.Items, y)
	return first, b.Items[0]
}

// Reset moves a helper's result, then reinitializes the old name.
// The two writes must affect independent buffers.
func Reset(xs []int, x int) (int, int) {
	items := Collect(xs)
	moved := items
	items = make([]int, 1)
	items[0] = x
	moved[0] = 7
	return moved[0], items[0]
}
