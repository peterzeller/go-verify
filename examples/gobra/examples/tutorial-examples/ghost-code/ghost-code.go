// Ported from the Gobra test regressions/examples/tutorial-examples/ghost-code.gobra.

package tutorial

func contains(s []int, x int) (isContained bool, idx int) {
	for i := 0; i < len(s); i += 1 {
		if s[i] == x {
			return true, i
		}
	}
	return false, 0
}
