// Ported from the Gobra test regressions/features/import/unqualified_import/functions/main3.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.
// gobra-diff[reason]: Go rejects a declaration that also arrives through a dot import, so bar3 is imported without a name.

package main3

import _ "github.com/peterzeller/go-verify/examples/gobra/features/import/unqualified_import/functions/bar3"

func foo() {
	res := bar()
	assert(res == 42)
}

func bar() (res int) {
	return 42
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
