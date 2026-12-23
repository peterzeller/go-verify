// Ported from the Gobra test same_package/basic/same-package1a.gobra.

package pkg

func foo() {
	var x int
	x = bar()
	assert(x == 1)
}
