package interfaces

// stream is an object that hands out one value after the other.
type stream interface {
	hasNext() bool
	next() int
}

// counter counts from f up to max.
type counter struct{ f, max int }

func (c *counter) hasNext() bool { return c.f < c.max }

func (c *counter) next() int {
	c.f++
	return c.f - 1
}

// limited hands out at most n values of another stream.
type limited struct {
	src stream
	n   int
}

func (l *limited) hasNext() bool { return l.n > 0 && l.src.hasNext() }

func (l *limited) next() int {
	l.n--
	return l.src.next()
}

// Skip changes s only.
func Skip(s, t stream) int {
	s.next()
	if t.hasNext() {
		return t.next()
	}
	return 0
}

// Two reads the object again after a call through the interface.
func Two() int {
	c := &counter{max: 3}
	s := stream(c)
	s.next()
	return c.max - c.f
}

// Drain counts the values that are left.
func Drain(s stream) int {
	n := 0
	for s.hasNext() {
		s.next()
		n++
	}
	return n
}

// FirstTwo drains a stream that wraps another one.
func FirstTwo() int {
	c := &counter{max: 10}
	return Drain(&limited{c, 2})
}
