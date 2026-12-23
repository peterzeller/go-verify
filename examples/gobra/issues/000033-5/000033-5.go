// Ported from the Gobra test regressions/issues/000033-5.gobra.

package main

func foo() {
	r := Rectangle{Width: 5, Height: 5}
	res := Square(5)
	assert(res == r)
}

type Rectangle struct {
	Width, Height int
}

func Square(res int) (r Rectangle) {
	return Rectangle{res, res}
}

func Square2(res int) (r Rectangle) {
	return Rectangle{res, res}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
