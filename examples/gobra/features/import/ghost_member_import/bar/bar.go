// Ported from the Gobra test regressions/features/import/ghost_member_import/bar/bar.gobra.

package bar

const tmp = 42

const Answer int = tmp

type Rectangle struct {
	Width, Height int
}

func (r *Rectangle) Area() (res int) {
	res = r.Width * r.Height
	return
}

func SquaredHypotenuse(r *Rectangle) (res int) {
	res = r.Width*r.Width + r.Height*r.Height
	return
}

func (r *Rectangle) GetWidth() (res int) {
	return r.Width
}

func Height(r *Rectangle) (res int) {
	return r.Height
}
