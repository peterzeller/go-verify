// Ported from the Gobra test regressions/features/import/constant_import/main.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/constant_import/bar"

func foo() {
	assert(b.Answer == 42)
	assert(b.DoesDeclOrderMatter)
	assert(b.BoolExprConst)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
