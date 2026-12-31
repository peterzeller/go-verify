// Ported from the Gobra test regressions/features/closures/closures-calldesc1.gobra.

package closuresCallDesc1

// This example shows how it is possible for a higher-order function to express
// that some calls happened (in any order, and there might be more calls)
type Calls interface {
	called(x int) bool
	res(x int, res int) bool
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func hof(cs Calls, f func(int) int, choice bool) (res int) {
	if choice {
		res = (f(2)) + (f(3))
	} else {
		res = (f(3)) + (f(2))
	}
	f(5)
	return
}

type Acc struct {
	accum *int
}

func (self Acc) called(x int) bool {
	return *self.accum >= x
}

func (self Acc) res(x int, y int) bool {
	return y >= x
}

func main() {
	accum := 0
	cl := func(x int) (y int) {
		accum += x
		return accum
	}
	assert(*(Acc{&accum}).accum >= 0)
	r := hof(Acc{&accum}, cl, true)
	assert(r >= 5)
	assert(accum >= 3)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
