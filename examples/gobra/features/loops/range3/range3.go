// Ported from the Gobra test regressions/features/loops/range3.gobra.

package pkg

func foo() {
	x := []int{1, 2, 3}
	for _, info := range x {
		bar(&info)
	}
}

func foo1() {
	x := []int{1, 2, 3}
	info := 0
	for _, info = range x {
		bar(&info)
	}
}

func bar(i *int) {
	*i = 3
}
