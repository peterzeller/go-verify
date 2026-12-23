// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces5.gobra.

package pkg

type A interface{}

type B interface{}

type C interface {
	A
	B
}

type X struct {
	x int
}

var _ C = *new(*X)
