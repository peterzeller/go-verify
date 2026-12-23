// Ported from the Gobra test regressions/features/import/namespace_import/main.gobra.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/namespace_import/bar"

// create a second type called Rectangle:
type Rectangle struct {
	Width, Height int
}

func (r *Rectangle) Area() (res int) {
	// note that this is on purpose a wrong implementation to assert
	// that the correct Rectangle type and method gets selected by Gobra
	return r.Width * r.Width
}

func foo() {
	r := b.Rectangle{Width: 2, Height: 5}
	res0 := r.Area()
	assert(res0 == 10)
	res1 := (*(b.Rectangle)).Area(&r)
	assert(res1 == 10)
	r1 := Rectangle{Width: 2, Height: 5}
	res2 := r1.Area()
	assert(res2 == 4)
	res3 := (*(Rectangle)).Area(&r1)
	assert(res3 == 4)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
