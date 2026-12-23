// Ported from the Gobra test regressions/features/globals/globals-simple01.gobra.

package pkg

var A int = 0

var B, C = f()

var _ = g()

var D struct{}

func f() (int, bool) {
	panic("abstract: the Gobra test assumes this contract")
}

func g() interface{} {
	panic("abstract: the Gobra test assumes this contract")
}

func testRead() {
	var v1 int = A
	assert(v1 == 1)
}

func testWrite() {
	C = false
}

// Variable hiding works correctly, as in Go
func tesVarHiding() {
	var A int = 0
	assert(A == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
