// Ported from the Gobra test regressions/issues/000033-1.gobra.

package main

func foo() {
	r := Rectangle{Width: 2, Height: 5}
	res := r.Area()
	assert(res == 10)
}

type Rectangle struct {
	Width, Height int
}

func (r Rectangle) Area() (res int) {
	return r.Width * r.Height
}

func (r Rectangle) Area2() (res int) {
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
