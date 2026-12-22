// Ported from the Gobra test regressions/features/interfaces/pointerAndTypeImplementing.gobra.

package pkg

type foo interface {
	bar() int
}

type t uint64

func (x t) bar() int {
	return 1
}

var _ foo = *new(t)

var _ foo = *new(*t)
