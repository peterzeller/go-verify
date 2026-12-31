// Ported from the Gobra test regressions/features/loops/loops-ghost-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = n` is added, because Go rejects unused variables.
func foo() {
	var n int
	_ = n
	for i := 0; i < 64; i++ {

	}
}
