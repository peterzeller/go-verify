// Ported from the Gobra test regressions/features/import/ghost_member_import/main.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/ghost_member_import/bar"

func foo() {
	assert(b.Answer == 42)
	r := b.Rectangle{Width: 2, Height: 5}
	res0 := r.Area()
	assert(res0 == 10)
	res1 := (*(b.Rectangle)).Area(&r)
	assert(res1 == 10)
	res2 := b.SquaredHypotenuse(&r)
	assert(res2 == 29)
	// asserting r.GetWidth() == 2 does not work as one currently cannot specify a custom postcondition for pure
	// functions or methods and the body is ignored (because it's an imported method)
	// assert r.GetWidth() == 2
	// assert (*(b.Rectangle)).GetWidth(&r) == 2
	assert(r.GetWidth() == (*(b.Rectangle)).GetWidth(&r))
	// assert b.Height(&r) == 10
	assert(b.Height(&r) == b.Height(&r))
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
