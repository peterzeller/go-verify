// Ported from the Gobra test regressions/features/import/mpredicate_import/bar/bar.gobra.

package bar

type Rectangle struct {
	Width, Height int
}

func (r *Rectangle) Area() (res int) {
	res = r.Width * r.Height
	return
}
