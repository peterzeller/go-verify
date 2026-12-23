// Ported from the Gobra test regressions/features/arrays/array-index-simple7.gobra.

package pkg

func clear_addressable() (a [64]int) {
	for i := 0; i < len(a); i++ {
		a[i] = 0
	}
	return
}

func clear_non_addressable(v int) (a [64]int) {
	for i := 0; i < len(a); i++ {
		a[i] = v
	}
	return
}
