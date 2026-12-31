// Ported from the Gobra test regressions/features/import/unqualified_import/functions/bar1/bar1.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.

package bar1

func Bar() {

}

func unusedFunc() {

}
