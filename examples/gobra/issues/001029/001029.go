// Ported from the Gobra test regressions/issues/001029.gobra.

package issue001029

// Output parameters of the surrounding function may be referenced in the
// precondition of an outline statement.
func foo() (r *int) {
	i := 0
	r = &i
	*r = 42
	return
}

// The outer function's output is also accepted in `preserves` clauses of an
// outline statement.
func foo2() (r *int) {
	i := 42
	r = &i
	return
}

// A closure literal declared inside a function may reference the outer
// function's named output parameter in its precondition.
// gobra-diff[code]: `_ = c` is added, because Go rejects unused variables.
func foo3() (r *int) {
	i := 42
	r = &i
	c := func() {

	}
	_ = c
	return
}
