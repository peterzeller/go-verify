// Ported from the Gobra test regressions/features/loops/loops-continue-label5.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func count_even(n int) (res int) {
	for i := 0; i < 10; i++ {
	label1:
		for j := 0; j < 10; j++ {
			for k := 0; k < 10; k++ {
			label2:
				for l := 0; l < 10; l++ {
					if k > 5 {
						continue label1
					}
					if l > 5 {
						continue label2
					}
				}
			}
		}
	}
	return
}
