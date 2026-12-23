// Ported from the Gobra test regressions/features/closures/closures-calldesc3.gobra.

package closuresCallDesc3

// This example shows how it is possible for a higher-order function to express
// that a certain specification is required to hold only once
type Once interface {
	res(n int) int
}

func hof(o Once, f func(int) int) (res int) {
	return f(42)
}

type OnceID struct {
	accum *int
}

func (self OnceID) res(n int) int {
	return n
}

func main() {
	accum := 0
	cl := func(x int) (y int) {
		accum += x
		return accum
	}
	assert(*(OnceID{&accum}).accum == 0)
	r := hof(OnceID{&accum}, cl)
	assert(r == 42)
	assert(accum == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
