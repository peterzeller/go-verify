// Ported from the Gobra test regressions/features/import/unqualified_import/methods/main.gobra.

package main

import . "github.com/peterzeller/go-verify/examples/gobra/features/import/unqualified_import/methods/bar"

func foo() {
	r := Rectangle{Width: 2, Height: 5}
	res0 := r.Area()
	assert(res0 == 10)
	res1 := (*(Rectangle)).Area(&r)
	assert(res1 == 10)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
