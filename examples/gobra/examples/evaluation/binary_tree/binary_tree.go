// Ported from the Gobra test regressions/examples/evaluation/binary_tree.gobra.

package trivial

type Tree struct {
	Left  *Tree
	Value int
	Right *Tree
}

func (self *Tree) Contains(v int) bool {
	return self != nil && self.contains(v)
}

// helper for non-nil trees, such that the tree predicate instance can serve as termination measure:
func (self *Tree) contains(v int) bool {
	return self.Value == v || (self.Left != nil && self.Left.contains(v)) || (self.Right != nil && self.Right.contains(v))
}

func (self *Tree) Insert(v int) (res *Tree) {
	if self == nil {
		res = &Tree{Value: v}
	} else {
		// approximation for balancing the tree by choosing left or right depending on the evenness of
		// the sum of v and self.value:
		if (self.Value+v)%2 == 0 {
			self.Left = self.Left.Insert(v)
		} else {
			self.Right = self.Right.Insert(v)
		}
		res = self
	}
	return
}

func (self *Tree) DeleteAll(v int) (res *Tree) {
	if self == nil {
		res = nil
	} else {
		newLeft := self.Left.DeleteAll(v)
		newRight := self.Right.DeleteAll(v)
		if self.Value == v {
			// delete this node
			if newLeft == nil {
				// at most one subtree, thus use other one:
				res = newRight
			} else if newRight == nil {
				// at most one subtree, thus use other one:
				res = newLeft
			} else {
				// both subtrees are present
				var leftMost int
				self.Right, leftMost = newRight.deleteLeftMost(v)
				// overwrite value that should be deleted:
				self.Value = leftMost
				self.Left = newLeft
				res = self
			}
		} else {
			self.Left = newLeft
			self.Right = newRight
			res = self
		}
	}
	return res
}

func (self *Tree) deleteLeftMost(v int) (res *Tree, leftMost int) {
	if self.Left != nil {
		// follow into left subtree as the minimum is the left most node
		self.Left, leftMost = self.Left.deleteLeftMost(v)
		res = self
	} else if self.Right != nil {
		// self.Value is the minimum but it has a right subtree
		// thus, replace n by its right subtree
		res, leftMost = self.Right, self.Value
	} else {
		// self.Value is the left-most node in the tree and it does not have any subtrees
		// simply delete it by returning nil
		res, leftMost = nil, self.Value
	}
	return res, leftMost
}
