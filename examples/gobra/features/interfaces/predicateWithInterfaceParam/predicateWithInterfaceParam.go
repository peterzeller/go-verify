// Ported from the Gobra test regressions/features/interfaces/predicateWithInterfaceParam.gobra.

package pkg

type AnInterface interface {
	getVal() int
}

type AnImplementation struct{}

func (impl *AnImplementation) getVal() int {
	return 42
}

func client() {
	impl := &AnImplementation{}
	assert(impl != nil)
	assert(impl.getVal() == 42)
	// this also works with first class predicates:
	assert(impl != nil)
	assert(impl.getVal() == 42)
	assert(impl != nil)
	assert(impl.getVal() == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
