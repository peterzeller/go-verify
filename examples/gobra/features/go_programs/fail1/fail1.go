// Ported from the Gobra test regressions/features/go_programs/fail1.gobra.

package test

// verification should succeed as lines starting with `//@` are treated as regular comments in `.gobra` files
// @ ensures false
func test() (res int) {
	res = 42
	return
}
