// Package lists reads numbers from a slice.
package lists

import "github.com/peterzeller/go-verify/examples/packages/source"

type cursor struct {
	data []int
	pos  int
}

func (c *cursor) Next() int {
	x := c.data[c.pos]
	c.pos++
	return x
}

func Read(data []int) source.Source { return &cursor{data, 0} }
