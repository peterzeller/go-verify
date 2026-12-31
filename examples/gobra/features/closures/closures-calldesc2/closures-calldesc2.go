// Ported from the Gobra test regressions/features/closures/closures-calldesc2.gobra.

package closuresCallDesc2

// This example shows how it is possible for a higher-order function to express
// that some calls happened in a specific order
type Calls interface{}

// gobra-diff[code]: the last `return` is added, because Go requires it.
// gobra-diff[code]: Gobra has `res = f(seq[int]{}, 2)`, `res += f(seq[int]{2}, 3)`, `res += f(seq[int]{2, 3}, 5)`.
func hof(cs Calls, f func(int) int) (res int) {
	res = f(2)
	res += f(3)
	res += f(5)
	return
}

type Acc struct {
	accum *int
}

// gobra-diff[code]: Gobra has `cl := func(ghost seq[int], x int)(y int) {`.
func main() {
	accum := 0
	cl := func(x int) (y int) {
		accum += x
		return accum
	}
	r := hof(Acc{&accum}, cl)
	assert(r == 2+(2+3)+(2+3+5))
	assert(accum == 2+3+5)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
