// Ported from the Gobra test regressions/issues/000272.gobra.

package issue272

import b "github.com/peterzeller/go-verify/examples/gobra/issues/000272/pkg"

func foo2() {
	r := &b.Rectangle{Width: 2, Height: 5}
	go r.Area()
}
