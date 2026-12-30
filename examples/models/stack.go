// Package models links Go data structures to mathematical types that their
// contracts declare.
package models

// Stack is a stack of numbers.
type Stack interface {
	Push(x int)
	Pop() int
}

// bounded is a stack with room for eight values.
type bounded struct {
	slots [8]int
	size  int
}

func (b *bounded) Push(x int) {
	b.slots[b.size] = x
	b.size++
}

func (b *bounded) Pop() int {
	x := b.slots[b.size-1]
	b.size--
	return x
}

// Swap exchanges the two values on top.
func Swap(s Stack) {
	x := s.Pop()
	y := s.Pop()
	s.Push(x)
	s.Push(y)
}
