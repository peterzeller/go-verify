// Ported from the Gobra test regressions/features/closures/closures-calldesc4-map.gobra.

package mapVec

type Inv interface{}

// gobra-diff[code]: Gobra has `v[i] = f(s[:i], v[i])`.
func mapVec(v []int, inv Inv, f func(int) int) {
	for i := 0; i < len(v); i += 1 {
		v[i] = f(v[i])
	}
}

type Times3 struct{}

// gobra-diff[code]: Gobra has `cl := func(ghost seq[int], x int)int {`.
func test1() {
	v := []int{1, 2, 3}
	cl := func(x int) int {
		return x * 3
	}
	mapVec(v, Times3{}, cl)
	assert(v[0] == 3)
	assert(v[1] == 6)
	assert(v[2] == 9)
}

type CntFrom struct {
	c    *int
	from int
}

// gobra-diff[code]: the `panic` is added, because the Gobra test has no `return`.
// gobra-diff[code]: Gobra has `cl := func(ghost seq[int], int)(y int) {`.
func test2() {
	v := []int{1, 2, 3}
	n := 7
	cl := func(int) (y int) {
		y = n
		n += 1
		panic("no return in the Gobra test")
	}
	mapVec(v, CntFrom{&n, 7}, cl)
	assert(v[0] == 7)
	assert(v[1] == 8)
	assert(v[2] == 9)
	assert(n == 10)
}

type Acc struct {
	s    *int
	from int
}

// gobra-diff[code]: Gobra has `cl := func(ghost seq[int], x int)(y int) {`.
func test3() {
	v := []int{1, 2, 3}
	a := 2
	cl := func(x int) (y int) {
		a += x
		return a
	}
	mapVec(v, Acc{&a, 2}, cl)
	assert(v[0] == 3)
	assert(v[1] == 5)
	assert(v[2] == 8)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
