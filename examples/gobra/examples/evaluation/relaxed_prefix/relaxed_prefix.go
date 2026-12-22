// Ported from the Gobra test regressions/examples/evaluation/relaxed_prefix.gobra.

package pkg

func is_relaxed_prefix(pat []int, s []int) (res bool, pivot int) {
	shift := 0
	i := 0
	pivot = -1
	res = true
	for i < len(s) && i < len(pat) && res {
		if pat[i] != s[i-shift] {
			if shift == 0 {
				shift = 1
				pivot = i
			} else {
				res = false
			}
		}
		i = i + 1
	}
	if res {
		if i < len(pat) {
			if shift == 0 {
				pivot = i
			} else {
				res = false
			}
		}
	}
	return
}
