// Ported from the Gobra test regressions/features/interfaces/multipleInterfaces2.gobra.

package pkg

type stream interface {
	hasNext() bool
	next() interface{}
}

type safeStream interface {
	safe() bool
	hasNext() bool
}

// implementation
type counter struct {
	f, max int
}

func (x *counter) hasNext() bool {
	return x.f < x.max
}

func (x *counter) safe() bool {
	return true
}

func (x *counter) next() (y interface{}) {
	y = x.f
	x.f += 1
	return
}

var _ stream = *new(*counter)

var _ safeStream = *new(*counter)
