// Ported from the Gobra test regressions/features/strings/string-slice-simple0.gobra.

package main

// gobra-diff[code]: `_ = y`, `_ = z` are added, because Go rejects unused variables.
func test1() {
	x := "hello"[0:3]
	assert(len(x) == 3)
	str1 := (x + "world")
	assert(len(str1) == 8)
	y := str1[0:6]
	_ = y
	str2 := "string_slice_test"
	z := str2[:]
	_ = z
}

// gobra-diff[code]: `_ = strSlice` is added, because Go rejects unused variables.
func test2() {
	l := 0
	h := f()
	str := "FooBar"
	strSlice := str[l:h]
	_ = strSlice
}

func f() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

type T string

func test3() {
	var str T = T("hello")
	assert(len(str[2:4]) == 2)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
