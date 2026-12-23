// Ported from the Gobra test regressions/features/ghost_members/ghost-method.gobra.

package main

type Rectangle struct {
	Width, Height int
}

func (r *Rectangle) GetWidth() (res int) {
	return r.Width
}

func main() {
	r := Rectangle{Width: 2, Height: 5}
	w := r.GetWidth()
	assert((*(Rectangle)).GetWidth(&r) == w)
	assert(w == 2)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
