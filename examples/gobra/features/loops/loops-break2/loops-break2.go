// Ported from the Gobra test regressions/features/loops/loops-break2.gobra.

package pkg

// gobra-diff[code]: `_ = contains5` is added, because Go rejects unused variables.
func foo() {
	var a [15]int
	for i := 0; i < cap(a); i++ {
		a[i] = i
	}
	var contains5 = false
	_ = contains5
	for i := 0; i < cap(a); i++ {
		if a[i] == 5 {
			contains5 = true
			break
		}
	}
}
