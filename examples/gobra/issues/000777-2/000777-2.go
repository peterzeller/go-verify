// Ported from the Gobra test regressions/issues/000777-2.gobra.

package issue000777

func h(i int) (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

func test(i int) {
	var x int
	_ = x
	if i == 0 {
		x = 0
	} else {
		x = h(i)
	}
}
