// Ported from the Gobra test regressions/examples/tutorial-examples/interfaces.gobra.

package tutorial

type stream interface {
	hasNext() bool
	next() interface{}
}

// implementation
type counter struct {
	f, max int
}

func (x *counter) hasNext() bool {
	return x.f < x.max
}

func (x *counter) next() (y interface{}) {
	y = x.f
	x.f += 1
	return
}

var _ stream = *new(*counter)

// client code
// gobra-diff[code]: `_ = z` is added, because Go rejects unused variables.
func client() {
	x := &counter{0, 50}
	var y stream = x
	var z interface{} = y.next()
	_ = z
}
