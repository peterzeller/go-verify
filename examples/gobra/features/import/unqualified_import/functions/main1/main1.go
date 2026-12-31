// Ported from the Gobra test regressions/features/import/unqualified_import/functions/main1.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.

package main1

import . "github.com/peterzeller/go-verify/examples/gobra/features/import/unqualified_import/functions/bar1"

func foo() {
	Bar()
}
