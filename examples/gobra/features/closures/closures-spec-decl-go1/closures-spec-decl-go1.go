// Ported from the Gobra test regressions/features/closures/closures-spec-decl-go1.go.

package closuresSpecDeclGo1

func hof(c func(int) int) (r int) {
	return c(1)
}

func client() {
	// `spec` remains usable as an identifier in Go code
	spec := 2
	c := func(x int) (r int) {
		return x + 1
	}
	r := hof(c)
	assert(r > 1)
	_ = spec
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
