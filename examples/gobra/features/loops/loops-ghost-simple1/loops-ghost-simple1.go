// Ported from the Gobra test regressions/features/loops/loops-ghost-simple1.gobra.

package pkg

func foo() {
	var n int
	_ = n
	for i := 0; i < 64; i++ {

	}
}
