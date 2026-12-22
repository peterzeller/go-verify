// Ported from the Gobra test regressions/features/ghost_members/ghost-function.gobra.

package main

type Rectangle struct {
	Width, Height int
}

func GetHeight(r *Rectangle) (res int) {
	return r.Height
}

func main() {
	r := Rectangle{Width: 2, Height: 5}
	h := GetHeight(&r)
	assert(h == GetHeight(&r))
	assert(h == 5)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
