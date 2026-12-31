// Ported from the Gobra test regressions/features/errors/bar/bar.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so error is capitalized here.

package bar

// redeclare interface Error:
type Error interface {
	Test() int
}
