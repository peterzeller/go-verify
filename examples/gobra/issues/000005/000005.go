// Ported from the Gobra test regressions/issues/000005.gobra.

package pkg

func recursive(x int) {
	recursive(x)
}
