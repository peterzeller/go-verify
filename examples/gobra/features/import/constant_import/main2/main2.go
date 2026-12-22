// Ported from the Gobra test regressions/features/import/constant_import/main2.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/constant_import/bar2"

// test whether constant evaluation works across packages
const Answer = b.Answer

const HasAnswer = b.HasAnswer

func foo() {
	assert(b.Answer == 42)
	assert(Answer == 42)
	assert(b.HasAnswer)
	assert(HasAnswer)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
