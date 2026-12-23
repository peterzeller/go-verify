// Ported from the Gobra test regressions/examples/evaluation/example-2-1.gobra.

package pkg

func incr(s []int, n int) {
	for i := 0; i < len(s); i += 1 {
		s[i] = s[i] + n
	}
}

func client() {
	a := [4]int{1, 2, 4, 8}
	incr(a[2:], 2)
	assert(a[0] == 1)
	assert(a[1] == 2)
	assert(a[2:][0] == a[2])
	assert(a[2:][1] == a[3])
	assert(a == [4]int{1, 2, 6, 10})
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
