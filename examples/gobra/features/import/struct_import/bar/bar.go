// Ported from the Gobra test regressions/features/import/struct_import/bar/bar.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so val is capitalized here.

package bar

type BarCell struct {
	Val int
}
