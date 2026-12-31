// Ported from the Gobra test regressions/features/loops/loops-continue2.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func count_even(n int) (res int) {
	res = 0
	var j int = 0
	for j < n {
		if j%2 == 0 {
			j++
			continue
		}
		j++
		res += 1
	}
	assert(0 <= j)
	assert(j <= n)
	assert(!(j%2 == 0) || res == j/2)
	assert(!(j%2 == 1) || res == (j-1)/2)
	assert(!(j < n))
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
