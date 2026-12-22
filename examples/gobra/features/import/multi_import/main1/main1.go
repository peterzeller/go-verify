// Ported from the Gobra test regressions/features/import/multi_import/main1.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/multi_import/bar"
import bar "github.com/peterzeller/go-verify/examples/gobra/features/import/multi_import/bar"
import . "github.com/peterzeller/go-verify/examples/gobra/features/import/multi_import/bar"

func foo() {
	assert(b.Answer == 42)
	assert(bar.Answer == 42)
	assert(Answer == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
