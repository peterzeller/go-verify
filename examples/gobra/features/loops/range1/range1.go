// Ported from the Gobra test regressions/features/loops/range1.gobra.

package pkg

// gobra-diff[code]: `_ = i` is added, because Go rejects unused variables.
// gobra-diff[code]: the last `return` is added, because Go requires it.
func foo(x []uint) (max uint) {
	max = x[0]
	for i, j := range x {
		_ = i
		if j > max {
			max = j
		}
	}
	return
}

// gobra-diff[code]: `_ = i` is added, because Go rejects unused variables.
func foo_arr() {
	x := [4]uint{1, 2, 3, 4}
	max := x[0]
	for i, j := range x {
		_ = i
		if j > max {
			max = j
		}
	}
}

func bar() {
	x := []uint{1, 2, 3}
	m := foo(x)
	assert1(x, m)
}

func bar2() {
	x := []int{1, 2, 3, 4, 5}
	sum := 0
	for i := range x {
		sum += i
	}
	assert(sum == len(x)*(len(x)-1)/2)
}

// gobra-diff[code]: `_ = j`, `_ = i` are added, because Go rejects unused variables.
func foo2() {
	x := []int{1, 2, 3, 4, 5}
	for _, j := range x {
		_ = j

	}
	for i, _ := range x {
		_ = i

	}
	for _, _ = range x {

	}
	for _ = range x {

	}
}

// gobra-diff[code]: `_ = i`, `_ = j`, `_ = y`, `_ = i`, `_ = j`, `_ = i`, `_ = j` are added, because Go rejects unused variables.
func foo3() {
	x := [0]int{}
	for i, j := range x {
		_ = i
		_ = j

	}
	y := []int{}
	_ = y
	for i, j := range x {
		_ = i
		_ = j

	}
	for i, j := range x {
		_ = i
		_ = j
		continue
		break
	}
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(x []uint, m uint) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
