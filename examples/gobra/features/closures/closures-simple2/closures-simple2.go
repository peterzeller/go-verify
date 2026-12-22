// Ported from the Gobra test regressions/features/closures/closures-simple2.gobra.

package closuresSimple2

type proof1 struct {
	x *int
}

func main() {
	x := 0
	c := func(n int) (m int) {
		x += n
		return x
	}
	assert(*(proof1{&x}).x >= 0)
	hof(c, proof1{&x})
}

func hof(c func(int) int, p interface{}) {
	v := c(42)
	assert(v >= 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
