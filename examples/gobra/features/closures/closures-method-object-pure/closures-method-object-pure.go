// Ported from the Gobra test regressions/features/closures/closures-method-object-pure.gobra.

package closuresMethodObjectPure

// Method objects can be created in pure functions with a termination measure: the function that Gobra
// generates to convert a receiver to a closure carries a termination measure itself.
type T struct {
	v int
}

func (t T) m() int {
	return t.v
}

func asClosure(t T) func() int {
	return t.m
}

type I interface {
	m() int
}

var _ I = *new(T)

func itfAsClosure(i I) func() int {
	return i.m
}
