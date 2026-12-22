// Ported from the Gobra test regressions/issues/001053-1.gobra.

package issue001053

import interfaces "github.com/peterzeller/go-verify/examples/gobra/issues/001053"

type MyItf interfaces.Derived

// Computing the method set of `S` promotes the members of `MyItf` and, thus,
// of `interfaces.Derived`. Resolving the interface embedded in `Derived` must
// happen within the imported package's tree, not in this package's tree.
type S struct {
	MyItf
}

func use(s S) {
	s.M()
}
