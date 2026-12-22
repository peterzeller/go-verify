// Ported from the Gobra test regressions/issues/000808.gobra.

package issue808

func test(m map[int]int) {
	for k, v := range m {
		_ = k
		_ = v

	}
}
