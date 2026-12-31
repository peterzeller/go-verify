// Ported from the Gobra test regressions/issues/000124-2.gobra.

package main

import "github.com/peterzeller/go-verify/examples/gobra/issues/000124/github.com/gobra"

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func main() {
	x := gobra.F()
	_ = x
}
