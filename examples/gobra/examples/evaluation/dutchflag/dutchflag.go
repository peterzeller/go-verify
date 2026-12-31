// Ported from the Gobra test regressions/examples/evaluation/dutchflag.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func dutchflag(s []int, mid int) (a int, b int) {
	i := 0
	j := 0
	k := len(s)
	for j < k {
		if s[j] < mid {
			tmp := s[i]
			s[i] = s[j]
			s[j] = tmp
			i = i + 1
			j = j + 1
		} else if s[j] > mid {
			tmp := s[j]
			s[j] = s[k-1]
			s[k-1] = tmp
			k = k - 1
		} else {
			j = j + 1
		}
	}
	a = i
	b = j
	assert1(a, s, mid)
	assert2(a, b, s, mid)
	assert3(b, s, mid)
	return
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(a int, s []int, mid int) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(a int, b int, s []int, mid int) {}

// assert3 states an assertion of the Gobra test that Go cannot evaluate.
func assert3(b int, s []int, mid int) {}
