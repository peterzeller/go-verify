package models

// Node is a node of a binary tree.
type Node struct {
	Left  *Node
	Value int
	Right *Node
}

// Mirror exchanges left and right in the whole tree.
func Mirror(n *Node) {
	if n == nil {
		return
	}
	Mirror(n.Left)
	Mirror(n.Right)
	n.Left, n.Right = n.Right, n.Left
}

// Twice doesn't change the tree.
func Twice(n *Node) {
	Mirror(n)
	Mirror(n)
}

// Root returns the value of the root.
func Root(n *Node) (value int, ok bool) {
	if n == nil {
		return 0, false
	}
	return n.Value, true
}

// First returns the first value of a slice.
func First(xs []int) (value int, ok bool) {
	if len(xs) == 0 {
		return 0, false
	}
	return xs[0], true
}
