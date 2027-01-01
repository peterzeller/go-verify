// Ported from the Gobra test regressions/features/loops/range_maps1.gobra.

package pkg

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
// gobra-diff[code]: the last `return` is added, because Go requires it.
func foo(x map[uint]int) (max uint) {
	max = 0
	for k, v := range x {
		_ = v
		if k > max {
			max = k
		}
	}
	return
}

func bar() {
	x := map[uint]int{1: 1, 2: 2, 3: 3}
	m := foo(x)
	assert1(x, m)
}

// gobra-diff[code]: `_ = k` is added, because Go rejects unused variables.
// gobra-diff[code]: the last `return` is added, because Go requires it.
func foo1(x map[int]uint) (max uint) {
	max = 0
	var k int
	_ = k
	var v uint
	for k, v = range x {
		if v > max {
			max = v
		}
	}
	return
}

func bar1() {
	x := map[int]uint{1: 1, 2: 2, 3: 3}
	m := foo1(x)
	assert2(x, m)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(x map[uint]int, m uint) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(x map[int]uint, m uint) {}
