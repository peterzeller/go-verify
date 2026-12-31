// Ported from the Gobra test regressions/features/adts/fields1.gobra.

package adts

// gobra-diff[code]: Gobra has `ghost var t tree = Node{1, Node{2, EmptyLeaf{}, EmptyLeaf{}}, Node{3, Leaf{4}, EmptyLeaf{}}}`.
func testTree() {

}

// gobra-diff[code]: Gobra has `ghost var l list = Cons{1, Cons{2, Cons{3, Cons{4, Nil{}}}}}`.
func testList() {

}

// gobra-diff[code]: Gobra has `ghost var e expression = Add{Mul{Lit{2}, Lit{3}}, Add{Lit{4}, Lit{20}}}`.
func testExpression() {

}
