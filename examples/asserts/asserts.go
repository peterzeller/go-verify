// Package asserts states facts inside function bodies.
package asserts

type Counter struct{ N int }

type node struct {
	value int
	next  *node
}

// Clamp meets again after its branches.
func Clamp(x, lo, hi int) int {
	if x < lo {
		x = lo
	} else if x > hi {
		x = hi
	}
	return x
}

func (c *Counter) Add(n int) { c.N += n }

func Twice(c *Counter) int {
	c.N = 1
	c.Add(2)
	c.Add(3)
	return c.N
}

// OrNew returns c, or a new counter if c is nil.
func OrNew(c *Counter) *Counter {
	if c == nil {
		c = &Counter{5}
	}
	return c
}

// Ends needs the order of the elements between the two that it returns.
func Ends(xs []int) (int, int) { return xs[0], xs[3] }

// Second needs to know that the list has a second node.
func Second(p *node) int { return p.next.value }

func Max(xs []int) int {
	m := xs[0]
	for _, x := range xs {
		if x > m {
			m = x
		}
	}
	return m
}

func Reset(xs []int) {
	xs[0] = 7
	if len(xs) > 1 {
		return
	}
}
