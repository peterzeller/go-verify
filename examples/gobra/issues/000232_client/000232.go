// Ported from the Gobra test regressions/issues/000232.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so foo is capitalized here.

package main

import "github.com/peterzeller/go-verify/examples/gobra/issues/000232/bug"

func bar(x bug.I) (y int) {
	return x.Foo()
}

func main() {}
