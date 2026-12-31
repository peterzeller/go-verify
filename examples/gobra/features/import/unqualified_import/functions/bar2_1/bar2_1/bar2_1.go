// Ported from the Gobra test regressions/features/import/unqualified_import/functions/bar2_1/bar2_1.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.

package bar2_1

func Bar() {

}

func unusedFunc() {

}
