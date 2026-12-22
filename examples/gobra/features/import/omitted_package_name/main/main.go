// Ported from the Gobra test regressions/features/import/omitted_package_name/main.gobra.

package main

import "github.com/peterzeller/go-verify/examples/gobra/features/import/omitted_package_name/lib/foo"
import bar "github.com/peterzeller/go-verify/examples/gobra/features/import/omitted_package_name/bar"

func client() {
	assert(bar.Answer == 42)
	assert(bar.DoesDeclOrderMatter)
	assert(bar.BoolExprConst)
	assert(foo.Foo == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
