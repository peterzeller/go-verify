// Ported from the Gobra test regressions/features/import/ghost_member_import/bar/bar.gobra.

package bar

const tmp = 42

// gobra-diff[code]: this constant is added.
const Answer int = tmp

type Rectangle struct {
	Width, Height int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (r *Rectangle) Area() (res int) {
	res = r.Width * r.Height
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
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
