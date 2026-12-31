// Ported from the Gobra test regressions/features/import/fpredicate_import/bar/bar.gobra.

package bar

type Rectangle struct {
	Width, Height int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (r *Rectangle) Area() (res int) {
	res = r.Width * r.Height
	return
}
