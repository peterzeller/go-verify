// Ported from the Gobra test regressions/issues/000232/bug/imported.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so foo is capitalized here.

package bug

type I interface {
	Foo() (y int)
}
