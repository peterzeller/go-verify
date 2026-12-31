// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces3.gobra.

package pkg

type foo interface {
	bar
	f() int
}

type bar interface{}

type test struct {
	n int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (x *test) f() (res int) {
	res = x.n
	return
}

var _ foo = *new(*test)
