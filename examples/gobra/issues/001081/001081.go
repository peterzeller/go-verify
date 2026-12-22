// Ported from the Gobra test regressions/issues/001081.gobra.

package mapsinterfacekey

// Tests maps whose key type is an interface type. Keys with a concrete type must be implicitly
// converted to the key type of the map, see https://github.com/viperproject/gobra/issues/1081.
type Node interface {
	Pos() int
}

type BlockStmt struct {
	list int
}

func (b *BlockStmt) Pos() int {
	return 0
}

type Metadata struct {
	block int
}

// lookups with a key of a concrete type
func lookup1(m map[Node]*Metadata, b *BlockStmt) (md *Metadata, ok bool) {
	md, ok = m[b]
	return md, ok
}

func lookup2(m map[Node]*Metadata, b *BlockStmt) *Metadata {
	return m[b]
}

// a key of a concrete type denotes the same key as the corresponding interface value
func lookup4(m map[Node]*Metadata, b *BlockStmt) {
	var n Node = b
	assert1(b, m, n)
	assert(m[b] == m[n])
}

// updates with a key of a concrete type
func update1(m map[Node]*Metadata, b *BlockStmt, md *Metadata) {
	m[b] = md
}

func update2(m map[Node]*Metadata, b *BlockStmt, md *Metadata) {
	var n Node = b
	m[b] = md
	assert(m[n] == md)
}

// map literals with keys of a concrete type
func lit1() {
	b := &BlockStmt{}
	md := &Metadata{}
	m := map[Node]*Metadata{b: md}
	assert2(b, m)
	assert(m[b] == md)
}

func lit2() {
	b := &BlockStmt{}
	md := &Metadata{}
	var n Node = b
	m := map[Node]*Metadata{n: md}
	assert3(b, m)
	assert(m[b] == md)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(b *BlockStmt, m map[Node]*Metadata, n Node) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(b *BlockStmt, m map[Node]*Metadata) {}

// assert3 states an assertion of the Gobra test that Go cannot evaluate.
func assert3(b *BlockStmt, m map[Node]*Metadata) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
