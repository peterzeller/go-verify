// Ported from the Gobra test regressions/features/import/unique_qualifiers/main4.gobra.

package main

import "github.com/peterzeller/go-verify/examples/gobra/features/import/unique_qualifiers/bar"
import b "github.com/peterzeller/go-verify/examples/gobra/features/import/unique_qualifiers/bar"

func test() {
	assert(bar.Answer == b.Answer)
	assert(bar.Answer == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
