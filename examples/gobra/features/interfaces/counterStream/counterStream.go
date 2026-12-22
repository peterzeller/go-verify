// Ported from the Gobra test regressions/features/interfaces/counterStream.gobra.
// Go only lets other packages use exported names, so counter, hasNext, next are capitalized here.

package main

import "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/counterImpl"

type stream interface {
	HasNext() bool
	Next() interface{}
}

var _ stream = *new(*counterImpl.Counter)

// client code
func client() {
	x := &counterImpl.Counter{0, 50}
	var y stream = x
	var z interface{} = y.Next()
	_ = z
}

func main() {}
