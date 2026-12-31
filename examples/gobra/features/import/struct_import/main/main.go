// Ported from the Gobra test regressions/features/import/struct_import/main.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so val is capitalized here.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/struct_import/bar"

func client() {
	c := b.BarCell{5}
	assert(c.Val == 5)
	d := &b.BarCell{10}
	assert(d.Val == 10)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
