// Ported from the Gobra test regressions/issues/000416.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so width, height are capitalized here.

package main

import pkg "github.com/peterzeller/go-verify/examples/gobra/issues/000416/importedImplementationPkg"
import "github.com/peterzeller/go-verify/examples/gobra/issues/000416/importedImplementationPkg/shape"

func main() {
	r := pkg.Rect{Width: 2, Height: 3}
	r.Area()
	Area(&r)
}

func Area(s shape.Shape) (ret int) {
	return s.Area()
}
