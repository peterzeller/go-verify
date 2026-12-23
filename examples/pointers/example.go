// Package pointers shows allocation, addresses of variables and aliases.
package pointers

// Swap exchanges two values. The pointers may be equal.
func Swap(p, q *int) {
	*p, *q = *q, *p
}

// Order returns its arguments in increasing order.
func Order(a, b int) (int, int) {
	if a > b {
		Swap(&a, &b)
	}
	return a, b
}

// Counter counts up to a limit.
type Counter struct {
	n, limit int
}

// NewCounter returns a pointer to a new object.
func NewCounter(limit int) *Counter {
	return &Counter{limit: limit}
}

// Step reports whether the counter is below its limit and counts if so.
func (c *Counter) Step() bool {
	if c.n >= c.limit {
		return false
	}
	c.n++
	return true
}

// OrNew returns the counter itself, or a new one if it is nil.
func (c *Counter) OrNew(limit int) *Counter {
	if c == nil {
		return NewCounter(limit)
	}
	return c
}

// Raise writes through the result of OrNew, which may be c.
func Raise(c *Counter, limit int) *Counter {
	d := c.OrNew(limit)
	d.limit = limit
	return d
}

// Both changes two distinct counters. A step of the first one leaves the
// second one unchanged.
func Both() int {
	first, second := NewCounter(3), Counter{n: 5, limit: 9}
	first.Step()
	second.n++
	return second.n
}

// Count increments a local variable through its address in a loop.
func Count(n int) int {
	total := 0
	p := &total
	for i := 0; i < n; i++ {
		*p += 1
	}
	return total
}

// Boxed returns the address of a local variable, which outlives the call.
func Boxed(v int) *int {
	x := v
	p := new(int)
	*p = x
	alias := &x
	*alias = *p + 1
	return alias
}
