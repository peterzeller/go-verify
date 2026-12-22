// Ported from the Gobra test regressions/features/slices/slice-init-simple1.gobra.

package pkg

func test1() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s := a[2:4]
	assert(len(s) == 2)
	assert(cap(s) == 4)
	assert(s[0] == a[2])
	assert(s[1] == a[3])
	assert(s[0] == 4)
	assert(s[1] == 8)
}

func test2() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s := a[:3]
	assert(len(s) == 3)
	assert(cap(s) == 6)
	assert(s[0] == 1)
	assert(s[1] == 2)
	assert(s[2] == 4)
}

func test3() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s := a[2:]
	assert(len(s) == 4)
	assert(cap(s) == 4)
	assert(s[0] == 4)
}

func test4() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s := a[:]
	assert(len(s) == len(a))
	assert(len(s) == 6)
	assert(cap(s) == cap(a))
	assert(cap(s) == 6)
	assert(s[0] == 1)
}

func test5() {
	a := [4]int{1, 2, 4, 8}
	s := a[1:]
	t := s[1:]
	assert(len(t) == 2)
	assert(cap(t) == 2)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
