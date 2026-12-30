package interfaces

type stream interface {
	hasNext() bool
	next() int
}

type counter struct{ f, max int }

func (c *counter) hasNext() bool { return c.f < c.max }

func (c *counter) next() int {
	c.f++
	return c.f - 1
}

type limited struct {
	src stream
	n   int
}

func (l *limited) hasNext() bool { return l.n > 0 && l.src.hasNext() }

func (l *limited) next() int {
	l.n--
	return l.src.next()
}
func Skip(s, t stream) int {
	s.next()
	if t.hasNext() {
		return t.next()
	}
	return 0
}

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

func FirstTwo() int {
	c := &counter{max: 10}
	return Drain(&limited{c, 2})
}
