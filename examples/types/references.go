package types

import "unsafe"

// A List refers to itself through a pointer.
type List struct {
	Head int
	Tail *List
}

type Tree struct {
	Label string
	Kids  []*Tree
	Index map[string]*Tree
}

func Push(l *List, x int) *List { return &List{Head: x, Tail: l} }

func Second(l *List) int {
	if l == nil || l.Tail == nil {
		return 0
	}
	return l.Tail.Head
}

func FirstKid(t *Tree) *Tree {
	if len(t.Kids) == 0 {
		return nil
	}
	return t.Kids[0]
}

func Find(t *Tree, name string) (*Tree, bool) {
	kid, ok := t.Index[name]
	return kid, ok
}

func Row(rows [][]int, i int) []int { return rows[i] }

func SetRow(rows [][]int, i int, row []int) { rows[i] = row }

func Clear(p *[]int) { *p = nil }

type Base struct{ ID int }

type Named struct {
	Base
	*List
	_    int
	Name string
}

func (n *Named) Rename(id int) int {
	n.ID = id
	n.Head = id
	return n.Base.ID + n.List.Head
}

type Point struct{ X, Y int }

func Mark(seen map[Point]bool, p Point, x int) bool {
	key := Point{X: x, Y: p.Y}
	old := seen[key]
	seen[key] = true
	return old
}

func Owner(m map[*Point]int, p *Point) int { return m[p] }

type Server struct {
	Handle func(string) int
	Done   chan struct{}
	Raw    unsafe.Pointer
}

func Configure(s *Server, h func(string) int, done chan struct{}) bool {
	if s.Handle == nil {
		s.Handle = h
	}
	s.Done = done
	return s.Done == done && s.Raw == nil
}

// A Menu contains itself without a pointer in between.
type Menu struct {
	Name  string
	Items []Menu
}

func FirstItem(m Menu) string {
	if len(m.Items) == 0 {
		return ""
	}
	return m.Items[0].Name
}

func AddItem(m Menu, item Menu) Menu {
	m.Items = append(m.Items, item)
	return m
}

func RenameItems(m Menu, name string) {
	for i := range m.Items {
		m.Items[i].Name = name
	}
}

type Scope struct {
	Size  int
	Inner map[string]Scope
}

func InnerSize(s Scope, name string) int { return s.Inner[name].Size }

func SetInner(s, inner Scope, name string) { s.Inner[name] = inner }
