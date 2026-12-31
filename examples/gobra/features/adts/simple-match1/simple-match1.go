// Ported from the Gobra test regressions/features/adts/simple-match1.gobra.

package adts

// gobra-diff[code]: Gobra has `return a > b ? a : b`; Go has no `? :`.
func max(a int, b int) (res int) {
	if a > b {
		return a
	}
	return b
}

func lemma1() {
	panic("abstract: the Gobra test assumes this contract")
}

func lemma2() {
	panic("abstract: the Gobra test assumes this contract")
}
