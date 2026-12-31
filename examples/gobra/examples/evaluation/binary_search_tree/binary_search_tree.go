// Ported from the Gobra test regressions/examples/evaluation/binary_search_tree.gobra.

package main

// import "fmt"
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

func (t *Tree) IsEmpty() (res bool) {
	return t.root == nil
}

// gobra-diff[code]: Gobra has `res = t.root.contains(value, dividend, none[int], none[int])`.
func (t *Tree) Contains(value int, dividend int) (res bool) {
	if t.root == nil {
		res = false
	} else {
		res = t.root.contains(value, dividend)
	}
	return res
}

// gobra-diff[code]: Gobra declares `func (n *node) contains(value int, ghost dividend int, ghost lowerBound, upperBound option[int]) (res bool)`.
// gobra-diff[code]: Gobra has `res = n.left.contains(value, dividend, lowerBound, some(n.value))`, `res = n.right.contains(value, dividend, some(n.value), upperBound)`.
func (n *node) contains(value int, dividend int) (res bool) {
	if n.value == value {
		res = true
	} else if value < n.value && n.left != nil {
		res = n.left.contains(value, dividend)
	} else if value > n.value && n.right != nil {
		res = n.right.contains(value, dividend)
	} else {
		res = false
	}
	return res
}

// gobra-diff[code]: Gobra has `t.root.insert(value, none[int], none[int])`.
func (t *Tree) Insert(value int) {
	if t.root == nil {
		t.root = &node{value: value}
	} else {
		t.root.insert(value)
	}
}

// gobra-diff[code]: Gobra declares `func (n *node) insert(value int, ghost lowerBound, upperBound option[int])`.
// gobra-diff[code]: Gobra has `n.left.insert(value, lowerBound, some(n.value))`, `n.right.insert(value, some(n.value), upperBound)`.
func (n *node) insert(value int) {
	if value < n.value {
		if n.left == nil {
			n.left = &node{value: value}
		} else {
			n.left.insert(value)
		}
	} else if value > n.value {
		if n.right == nil {
			n.right = &node{value: value}
		} else {
			n.right.insert(value)
		}
	}
}

// gobra-diff[code]: Gobra has `t.root = t.root.delete(value, none[int], none[int])`.
func (t *Tree) Delete(value int) {
	if t.root != nil {
		t.root = t.root.delete(value)
	}
}

// gobra-diff[code]: Gobra declares `func (n *node) delete(value int, ghost lowerBound, upperBound option[int]) (res *node)`.
// gobra-diff[code]: Gobra has `n.left = n.left.delete(value, lowerBound, some(n.value))`, `n.right = n.right.delete(value, some(n.value), upperBound)`, `n.right, minValue = n.right.deleteMinimum(some(n.value), upperBound)`, `n.left.convert(lowerBound, some(n.value), lowerBound, some(minValue))`, `ghost res.convert(lowerBound, some(n.value), lowerBound, upperBound)`, `ghost res.convert(some(n.value), upperBound, lowerBound, upperBound)`.
func (n *node) delete(value int) (res *node) {
	if value < n.value && n.left != nil {
		n.left = n.left.delete(value)
		res = n
	} else if value > n.value && n.right != nil {
		n.right = n.right.delete(value)
		res = n
	} else if value == n.value {
		// delete this node
		if n.left != nil && n.right != nil {
			// find minimum in right subtree (i.e. the leftmost node in the right subtree)
			// use the minimum as new value for the current node
			// delete old node storing minimum
			var minValue int
			n.right, minValue = n.right.deleteMinimum()
			if n.left != nil {

			}
			// overwrite value that should be deleted:
			n.value = minValue
			res = n
		} else if n.left != nil {
			// this node has a single child thus replace this node by its child:
			res = n.left
		} else if n.right != nil {
			// this node has a single child thus replace this node by its child:
			res = n.right
		} else {
			// this node does not have children
			// simply delete it by returning nil
			res = nil
		}
	}
	return res
}

// gobra-diff[code]: Gobra declares `func (n *node) deleteMinimum(ghost lowerBound, upperBound option[int]) (res *node, minimum int)`.
// gobra-diff[code]: Gobra has `n.left, minimum = n.left.deleteMinimum(lowerBound, some(n.value))`.
func (n *node) deleteMinimum() (res *node, minimum int) {
	if n.left != nil {
		// follow into left subtree as the minimum is the left most node
		n.left, minimum = n.left.deleteMinimum()
		res = n
	} else if n.right != nil {
		// n.value is the minimum but it has a right subtree
		// thus, replace n by its right subtree
		res, minimum = n.right, n.value
	} else {
		// n.value is the minimum and it does not have any subtrees
		// simply delete it by returning nil
		res, minimum = nil, n.value
	}
	return res, minimum
}

// gobra-diff[code]: Gobra declares `func (n *node) getMinimum(ghost lowerBound, upperBound option[int]) (res int)`.
// gobra-diff[code]: Gobra has `res = n.left.getMinimum(lowerBound, some(n.value))`.
func (n *node) getMinimum() (res int) {
	if n.left == nil {
		res = n.value
	} else {
		res = n.left.getMinimum()
	}
	return res
}

func main() {
	value0 := 2
	value1 := 5
	value2 := 42
	t := client0(value0)
	client1(t, value1)
	client2(t, value2)
}

func client0(value int) (t *Tree) {
	t = NewTree()
	t.Insert(value)
	t.Delete(value)
	return t
}

// gobra-diff[code]: Gobra has `var oldValues = t.sortedValues()`, `var newValues = t.sortedValues()`.
func client1(t *Tree, value int) {
	t.Contains(value, 2)
}

// gobra-diff[code]: Gobra has `var oldValues = t.sortedValues()`, `var newValues = t.sortedValues()`, `ghost if (value elem oldValues) {`, `else {`.
func client2(t *Tree, value int) {
	// insert a new value
	t.Insert(value)
}
