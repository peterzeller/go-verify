// Ported from the Gobra test regressions/features/import/unqualified_import/functions/bar3/bar3.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so bar is capitalized here.

package bar3

func Bar() (res int) {
	return 0
}

func unusedFunc() {

}
