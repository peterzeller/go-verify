// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces2.gobra.

package pkg

type foo interface {
	bar
	f()
}

type bar interface {
	g() (res int)
}

type test int

func (x test) f() {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test) g() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

var _ foo = *new(test)
