// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces6.gobra.

package pkg

type A interface{}

type B interface {
	A
	f()
}
