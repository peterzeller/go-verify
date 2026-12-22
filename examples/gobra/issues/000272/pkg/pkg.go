// Ported from the Gobra test regressions/issues/000272/pkg/pkg.gobra.

package pkg

type Rectangle struct {
	Width, Height int
}

func (self *Rectangle) Area() {
	panic("abstract: the Gobra test assumes this contract")
}
