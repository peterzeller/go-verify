// Ported from the Gobra test regressions/features/globals/impl-shorthand-simple01.gobra.
// Go forbids methods on a named pointer type, so the receiver is *Impl.

package pkg

type Ifc interface {
	f()
}

type Impl struct{}

func (i *Impl) f() {
	return
}

var _ Ifc = (*Impl)(nil)
