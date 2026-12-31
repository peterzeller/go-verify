// Ported from the Gobra test regressions/features/globals/impl-shorthand-simple01.gobra.
// gobra-diff[reason]: Go forbids methods on a named pointer type, so the receiver is *Impl.

package pkg

type Ifc interface {
	f()
}

// gobra-diff[code]: Gobra has `type Impl *struct{}`.
type Impl struct{}

// gobra-diff[code]: Gobra declares `func (i Impl) f()`.
func (i *Impl) f() {
	return
}

var _ Ifc = (*Impl)(nil)
