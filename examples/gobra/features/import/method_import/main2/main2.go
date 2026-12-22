// Ported from the Gobra test regressions/features/import/method_import/main2.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/method_import/bar2"

func foo() {
	r := b.CreateRectangle()
	res0 := r.Area()
	assert(res0 == 10)
	res1 := (*(b.Rectangle)).Area(r)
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
