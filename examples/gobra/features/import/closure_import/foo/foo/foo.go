// Ported from the Gobra test regressions/features/import/closure_import/foo/foo.gobra.

package foo

type I1 interface {
	getx() int
}

type S1 struct {
	x int
}

func (self S1) getx() (r int) {
	return self.x
}

func p1(x int) (r int) {
	return x + 1
}
