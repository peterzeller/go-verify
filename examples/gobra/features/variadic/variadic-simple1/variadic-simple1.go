// Ported from the Gobra test regressions/features/variadic/variadic-simple1.gobra.

package variadic

func Print(a ...int) {
	// a is treated as a slice; len(a) is supported
	for i := 0; i < len(a); i++ {

	}
}

func Set(a ...int) {
	a[0] = 10
}

func test1() {
	Print()
	Print(1, 2, 3)
	Set(1, 2, 3)
	s := []int{1, 2, 3}
	// a slice is correctly unpacked
	Set(s...)
	// the underlying slice is modified, like in Go
	assert(s[0] == 10)
	// the value of a variable remains the same, like in Go
	x := 1
	Set(x)
	assert(x == 1)
	Set([]int{2, 4}...)
}

func f0(a ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func f1(a int, b ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func f2(arg1 ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func f3(arg1 int, arg2 ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func f4(arg1 int, arg2 ...bool) {
	panic("abstract: the Gobra test assumes this contract")
}

func multipleInt() (int, int, int) {
	panic("abstract: the Gobra test assumes this contract")
}

func multipleBool() (int, bool, bool) {
	panic("abstract: the Gobra test assumes this contract")
}

// Go function chaining works with variadic functions
func test2() {
	f0(multipleInt())
	f1(multipleInt())
	f2(multipleInt())
	f3(multipleInt())
	f4(multipleBool())
}

func f5(arg1 ...[]int) {
	panic("abstract: the Gobra test assumes this contract")
}

func test3() {
	f5([]int{1}, []int{2})
}

func SetGhost(a ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func test4() {
	SetGhost()
	v1 := []int{1, 2, 3}
	SetGhost(v1...)
	v2 := []int{1, 2, 3}
	SetGhost(v2...)
}

func g(a ...interface{}) {
	panic("abstract: the Gobra test assumes this contract")
}

func test5() {
	g([]interface{}{1, 2, 3})
	g(true, 1, []int{1, 2})
}

func h(a int, b ...int) {
	panic("abstract: the Gobra test assumes this contract")
}

func test6() {
	h(1)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
