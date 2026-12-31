// Ported from the Gobra test stats_collector/pkg2/pkg2.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so width, height, radius are capitalized here.

package pkg2

import "github.com/peterzeller/go-verify/examples/gobra/stats_collector/pkg1"

type Rect struct {
	Width  int
	Height int
}

func (r *Rect) Size() bool {
	return r.Width > 0 && r.Height > 0
}

func (r *Rect) Area() (ret int) {
	return r.Width * r.Height
}

var _ pkg1.Shape = *new(*Rect)

type Circle struct {
	Radius int
}

func (c *Circle) Size() bool {
	return c.Radius > 0
}

func (c *Circle) Area() (ret int) {
	return c.Radius * c.Radius * 3
}

var _ pkg1.Shape = *new(*Circle)
