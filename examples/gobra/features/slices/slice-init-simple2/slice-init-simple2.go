// Ported from the Gobra test regressions/features/slices/slice-init-simple2.gobra.

package pkg

func test1() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s1 := a[2:4]
	s2 := s1[1:4]
	assert(len(s1) == 2)
	assert(len(s2) == 3)
	assert(cap(s1) == 4)
	assert(cap(s2) == 3)
	assert(s2[0] == 8)
	assert(s2[1] == 16)
	assert(s2[2] == 32)
}

func test2() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s1 := a[2:4]
	s2 := s1[:3]
	assert(len(s1) == 2)
	assert(len(s2) == 3)
	assert(cap(s1) == 4)
	assert(cap(s2) == 4)
	assert(s2[0] == 4)
	assert(s2[1] == 8)
	assert(s2[2] == 16)
	assert1(s1, s2)
}

func test3() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s1 := a[2:5]
	s2 := s1[1:]
	assert(len(s1) == 3)
	assert(len(s2) == 2)
	assert(cap(s1) == 4)
	assert(cap(s2) == 3)
	assert(s2[0] == 8)
	assert(s2[1] == 16)
	assert2(s2, s1)
}

func test4() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s1 := a[3:5]
	s2 := s1[:]
	assert(len(s1) == 2)
	assert(len(s2) == 2)
	assert(cap(s1) == 3)
	assert(cap(s2) == 3)
	assert(s2[0] == 8)
	assert(s2[1] == 16)
	assert3(s1, s2)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(s1 []int, s2 []int) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(s2 []int, s1 []int) {}

// assert3 states an assertion of the Gobra test that Go cannot evaluate.
func assert3(s1 []int, s2 []int) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
