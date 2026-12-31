// Ported from the Gobra test regressions/features/errors/error-simple3.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so error is capitalized here.

package pkg

import b "github.com/peterzeller/go-verify/examples/gobra/features/errors/bar"

func foo(e b.Error) int {
	// this does work in Gobra since we explicitly specify that the Error interface from package bar should be used:
	// (note that this does not work in Go as Error is not exported because it is written with a lower-case letter)
	return e.Test()
}
