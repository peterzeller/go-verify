// Ported from the Gobra test regressions/issues/000416/importedImplementationPkg/importedImplementationPkg.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so width, height are capitalized here.

package pkg

import shape "github.com/peterzeller/go-verify/examples/gobra/issues/000416/importedImplementationPkg/shape"

type Rect struct {
	Width  int
	Height int
}

func (r *Rect) Size() bool {
	return r.Width >= 0 && r.Height >= 0
}

func (r *Rect) Area() (ret int) {
	return r.Width * r.Height
}

var _ shape.Shape = *new(*Rect)
