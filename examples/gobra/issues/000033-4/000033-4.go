// Ported from the Gobra test regressions/issues/000033-4.gobra.

package main

func foo() {
	r := Rectangle{Width: 2, Height: 5}
	res := r.NewWithWidth(10)
	assert(res == Rectangle{Width: 10, Height: 5})
}

type Rectangle struct {
	Width, Height int
}

func (x Rectangle) NewWithWidth(res int) (r Rectangle) {
	return Rectangle{res, x.Height}
}

func (x Rectangle) NewWithWidth2(res int) (r Rectangle) {
	return Rectangle{res, x.Height}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
