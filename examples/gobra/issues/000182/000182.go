// Ported from the Gobra test regressions/issues/000182.gobra.

package pkg

type Tree struct {
	root *node
}

type node struct {
	value int
	left  *node
	right *node
}

func NewTree() (t *Tree) {
	t = new(Tree)
	return t
}
