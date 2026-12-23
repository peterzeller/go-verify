// Ported from the Gobra test regressions/features/import/unqualified_import/methods/bar/bar.gobra.

package bar

type Rectangle struct {
	Width, Height int
}

func (r *Rectangle) Area() (res int) {
	return r.Width * r.Height
}
