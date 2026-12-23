// Ported from the Gobra test regressions/issues/000506-1.gobra.

package main

type ItfcT interface {
	f() (n int)
}

type ImplT struct{}

func (i ImplT) f() (n int) {
	return 0
}

var _ ItfcT = *new(ImplT)

func main() {}
