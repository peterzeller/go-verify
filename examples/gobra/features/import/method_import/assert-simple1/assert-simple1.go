// Ported from the Gobra test regressions/features/import/method_import/assert-simple1.gobra.

package pkg

import stubAssert "github.com/peterzeller/go-verify/examples/gobra/features/import/method_import/assertPkg"

func foo() {
	if stubAssert.On {
		stubAssert.Must(5 == 5)
	}
}
