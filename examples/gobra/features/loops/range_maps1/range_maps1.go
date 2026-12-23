// Ported from the Gobra test regressions/features/loops/range_maps1.gobra.

package pkg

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
	_ = m
}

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
	_ = m
}
