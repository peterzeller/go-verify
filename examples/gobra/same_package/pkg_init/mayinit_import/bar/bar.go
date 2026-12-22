// Ported from the Gobra test same_package/pkg_init/mayinit_import/bar/bar.gobra.

package bar

var A int = Double(21)

func Double(x int) (res int) {
	return 2 * x
}
