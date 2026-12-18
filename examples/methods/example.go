package methods

type Position struct{ At int }

type Cursor struct {
	Tokens []int
	Pos    Position
}

// Current reads the cursor's slice through a copy of the receiver.
func (c Cursor) Current() int {
	return c.Tokens[c.Pos.At]
}

// Take reads one element, then advances the caller's cursor.
func (c *Cursor) Take() int {
	v := c.Current()
	c.Pos.At++
	return v
}

// Table has a distinct Current method and a nested map.
type Table struct {
	Values map[string]int
	Key    string
}

func (t *Table) Current() int {
	return t.Values[t.Key]
}

// Bookmark can point to an existing position without owning the cursor.
type Bookmark struct{ Start *Position }

func (b Bookmark) Current() int {
	if b.Start == nil {
		return 0
	}
	return b.Start.At
}

// Count traverses the tokens without advancing the cursor.
func (c *Cursor) Count(token int) int {
	n := 0
	for _, v := range c.Tokens {
		if v == token {
			n++
		}
	}
	return n
}
