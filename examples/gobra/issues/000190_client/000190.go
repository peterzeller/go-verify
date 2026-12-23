// Ported from the Gobra test regressions/issues/000190.gobra.

package issue190

import B "github.com/peterzeller/go-verify/examples/gobra/issues/000190/pkg"

func nonInitialized(t *B.T) {
	panic("abstract: the Gobra test assumes this contract")
}
