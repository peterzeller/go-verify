// Ported from the Gobra test regressions/issues/000033-3.gobra.

package main

func foo() {
	r := Rectangle{Width: 2, Height: 5}
	x := Rectangle{Width: 0, Height: 0}
	res := x.OtherArea(r)
	assert(res == 10)
}

type Rectangle struct {
	Width, Height int
}

func (x Rectangle) OtherArea(r Rectangle) (res int) {
	return r.Width * r.Height
}

func (x Rectangle) OtherArea2(r Rectangle) (res int) {
	return r.Width * r.Height
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
