// Ported from the Gobra test regressions/features/import/method_import/bar2/bar2.gobra.

package bar2

type Rectangle struct {
	Width, Height int
}

func CreateRectangle() (res *Rectangle) {
	return &Rectangle{Width: 2, Height: 5}
}

func (r *Rectangle) Area() (res int) {
	return r.Width * r.Height
}
