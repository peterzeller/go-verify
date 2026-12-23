// Ported from the Gobra test regressions/features/closures/closures-simple3-pure.gobra.

package closuresSimple3Pure

type proof1 struct {
	x *int
}

func main() {
	x := 10
	c := func(n int) (m int) {
		return x + n
	}
	assert(c(2) == 12)
	assert(*(proof1{&x}).x >= 0)
	r := hof(c, proof1{&x})
	assert(r >= 0)
	x = x + 5
	assert(c(5) == 20)
}

func hof(c func(int) int, p interface{}) (r int) {
	return c(42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
