// Ported from the Gobra test regressions/issues/000697.gobra.

package issue000697

import pkg "github.com/peterzeller/go-verify/examples/gobra/issues/000697/pkg"

type Impl struct {
	x *int
}

func main() {
	x := 0
	cl := func() int {
		x += 42
		return x
	}
	impl := Impl{&x}
	pkg.Invoke(cl, impl)
}
