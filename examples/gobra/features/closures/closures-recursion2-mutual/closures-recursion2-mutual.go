// Ported from the Gobra test regressions/features/closures/closures-recursion2-mutual.gobra.

package closuresMutualRecursion

type Inv interface{}

type EvenInv struct {
	e *func(int) bool
	o *func(int) bool
}

type OddInv struct {
	e *func(int) bool
	o *func(int) bool
}

func main() {
	var e func(int) bool
	var o func(int) bool
	e = func(x int) (even bool) {
		if x == 0 {
			return true
		} else {
			return o(x - 1)
		}
	}
	o = func(y int) (odd bool) {
		if y == 0 {
			return false
		} else {
			return e(y - 1)
		}
	}
}
