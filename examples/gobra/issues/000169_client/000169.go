// Ported from the Gobra test regressions/issues/000169.gobra.

package pkg

import "github.com/peterzeller/go-verify/examples/gobra/issues/000169/pkg2"

func f(t *pkg2.T, y int) int {
	panic("abstract: the Gobra test assumes this contract")
}
