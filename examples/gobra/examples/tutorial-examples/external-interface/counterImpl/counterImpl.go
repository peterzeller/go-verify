// Ported from the Gobra test regressions/examples/tutorial-examples/external-interface/counterImpl/counterImpl.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so counter, hasNext, next, f, max are capitalized here.

package counterImpl

// implementation
type Counter struct {
	F, Max int
}

func (x *Counter) HasNext() (res bool) {
	return x.F < x.Max
}

func (x *Counter) Next() (y interface{}) {
	y = x.F
	x.F += 1
	return
}
