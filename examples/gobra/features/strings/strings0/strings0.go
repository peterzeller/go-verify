// Ported from the Gobra test regressions/features/strings/strings0.gobra.

package main

// gobra-diff[code]: `_ = s0`, `_ = s1`, `_ = s3`, `_ = s4` are added, because Go rejects unused variables.
func test() {
	s0 := "test0"
	_ = s0
	s1 := `test1`
	_ = s1
	/*
	   	multi line raw strings are currently not supported by the preprocessor

	   s2 := `\n
	   \n`
	*/
	s3 := "\""
	_ = s3
	s4 := "Hello, world!\n"
	_ = s4
}

func dfltTest() {
	var s1 string
	s2 := ""
	assert(s1 == s2)
}

func lenTest() {
	h1 := "hello"
	h2 := "world"
	assert(len(h1) == 5)
	assert(len(h2) == 5)
	assert(len(h1+h2) == 10)
}

func sharedStrTest() {
	s := "test"
	res := getStr(&s)
	assert(res == "test")
}

func stringEqTest() {
	h1 := "hello"
	var h2 = "hello"
	assert(h1 == h2)
	var h3 string = "heooo"
	assert(h1 != h3)
}

func id(s string) string {
	return s
}

func getStr(s *string) (res string) {
	return *s
}

func comp(s1 string, s2 string) int {
	if s1 == s2 {
		return 0
	} else if s1 < s2 {
		return -1
	} else {
		return 1
	}
}

func convStringBytesIndexing(s string) {
	sl := []byte(s)
	assert(sl[0] == s[0])
}

func convBytesStringIndexing(s []byte) {
	str := string(s)
	assert(str[0] == s[0])
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
