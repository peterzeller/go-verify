// Ported from the Gobra test regressions/features/import/simple_type_import/main.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/simple_type_import/bar"

func client() {
	var b1 b.BarType1 = 5
	var b2 b.BarType2 = 10
	assert(b1 == 5)
	assert(b2 == 10)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
