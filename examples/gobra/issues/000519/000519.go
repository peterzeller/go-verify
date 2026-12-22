// Ported from the Gobra test regressions/issues/000519.gobra.

package main

type I interface {
	Value() int
	Zero() (i I)
}

type S struct {
	value int
}

func (s *S) Value() int {
	return s.value
}

func (s *S) Zero() (i I) {
	n := &S{}
	n.value = 0
	return n
}

var _ I = *new(*S)

func main() {}
