// Ported from the Gobra test regressions/features/structs/literals2.gobra.

package pkg

type Element struct {
	Next  *Element
	Value any
}

func client1() {
	e := &Element{Value: (interface{})(1)}
	_ = e
}

func client2() {
	e := &Element{Value: 1}
	_ = e
}

type T interface {
	m() int
}

type X struct{}

func (x X) m() int {
	panic("abstract: the Gobra test assumes this contract")
}

func client3() {
	T(X{}).m()
}
