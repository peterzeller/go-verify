// Ported from the Gobra test regressions/features/loops/loops-break-label2.gobra.

package pkg

func foo() {
	var a [15][15]int
	for i := 0; i < 15; i++ {
		for j := 0; j < 15; j++ {
			a[i][j] = i
		}
	}
	a[0][0] = 3
	var contains5 = false
	var k int = 0
	var l int = 0
l:
	for i := 0; i < 15; i++ {
		for j := 0; j < 15; j++ {
			if a[i][j] == 5 {
				k = i
				l = j
				assert(a[k][l] == 5)
				contains5 = true
				break l
			}
		}
	}
	assert(contains5 == (a[k][l] == 5))
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
