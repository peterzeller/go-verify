// Ported from the Gobra test regressions/features/closures/closures-refine-interface.gobra.

package closureRefineInterface

type I1 interface {
	f(n int) (r int)
}

type S1 struct {
	x int
}

func (self S1) f(n int) int {
	return 2*n + 2*self.x
}

func hof(i I1, a int) (r int) {
	r = i.f(a)
	assert(r >= 2*a)
	assert(r%2 == 0)
	return r + 2
}

func main() {
	r := hof(S1{10}, 4)
	assert(r >= 10)
	assert(r%2 == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
