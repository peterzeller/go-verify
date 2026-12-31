// Ported from the Gobra test regressions/features/loops/range2.gobra.

package pkg

func foo() {
	x := []uint{1, 2, 3}
	y := []uint{0, 0, 0}
	z := []int{0, 0}
	max := x[0]
	for z[1], y[2] = range x {
		if y[2] > max {
			max = y[2]
		}
	}
	assert1(x, max)
}

// gobra-diff[code]: `_ = i`, `_ = j` are added, because Go rejects unused variables.
func foo2() {
	x := []uint{1, 2, 3}
	var i uint
	_ = i
	var j int
	_ = j
	for j, _ = range x {

	}
	for _ = range x {

	}
	for _, i = range x {

	}
	for j = range x {

	}
	for _ = range x {
		continue
		break
	}
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(x []uint, max uint) {}
