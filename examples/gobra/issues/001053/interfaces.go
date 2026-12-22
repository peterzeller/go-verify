// Ported from the Gobra test regressions/issues/001053/interfaces.gobra.

package interfaces

type Base interface {
	M()
}

type Derived interface {
	Base
}
