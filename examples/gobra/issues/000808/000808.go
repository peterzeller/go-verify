// Ported from the Gobra test regressions/issues/000808.gobra.

package issue808

// gobra-diff[code]: `_ = k`, `_ = v` are added, because Go rejects unused variables.
func test(m map[int]int) {
	for k, v := range m {
		_ = k
		_ = v

	}
}
