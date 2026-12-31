// Ported from the Gobra test regressions/features/import/function_import/main.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.

package main

import b "github.com/peterzeller/go-verify/examples/gobra/features/import/function_import/bar"

func foo() {
	b.Bar()
}

func foo2() {
	go b.Bar()
}

func main() {}
