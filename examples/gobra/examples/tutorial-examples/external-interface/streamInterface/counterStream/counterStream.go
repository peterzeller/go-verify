// Ported from the Gobra test regressions/examples/tutorial-examples/external-interface/streamInterface/counterStream.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so counter, hasNext, next are capitalized here.

package main

import "github.com/peterzeller/go-verify/examples/gobra/examples/tutorial-examples/external-interface/counterImpl"

type stream interface {
	HasNext() bool
	Next() interface{}
}

var _ stream = *new(*counterImpl.Counter)

// client code
// gobra-diff[code]: `_ = z` is added, because Go rejects unused variables.
func client() {
	x := &counterImpl.Counter{0, 50}
	var y stream = x
	var z interface{} = y.Next()
	_ = z
}

func main() {}
