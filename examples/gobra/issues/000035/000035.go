// Ported from the Gobra test regressions/issues/000035.gobra.

package main

func foo() (res struct {
	Number int
}) {
	panic("abstract: the Gobra test assumes this contract")
}

func main() {
	res1 := foo()
	assert(res1 == struct {
		Number int
	}{42})
	res2 := foo()
	assert(res2 == struct {
		Number int
	}{42})
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
