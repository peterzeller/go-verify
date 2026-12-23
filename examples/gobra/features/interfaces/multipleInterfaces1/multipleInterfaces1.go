// Ported from the Gobra test regressions/features/interfaces/multipleInterfaces1.gobra.

package pkg

type stream interface {
	hasNext() bool
	next() interface{}
}

type cell interface {
	value() int
	setValue(i int)
}

// implementation
type counter struct {
	f, max int
}

func (x *counter) hasNext() bool {
	return x.f < x.max
}

func (x *counter) value() int {
	return x.f
}

func (x *counter) setValue(i int) {
	x.f = i
}

func (x *counter) next() (y interface{}) {
	y = x.f
	x.f += 1
	return
}

var _ stream = *new(*counter)

var _ cell = *new(*counter)
