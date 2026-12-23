// Ported from the Gobra test regressions/issues/001053.gobra.

package issue001053

import interfaces "github.com/peterzeller/go-verify/examples/gobra/issues/001053"

func use(x interfaces.Derived) {
	x.M()
}
