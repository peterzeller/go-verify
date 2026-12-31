// Ported from the Gobra test regressions/issues/000282.gobra.

package issue282

// gobra-diff[code]: `_ = slice` is added, because Go rejects unused variables.
func variadic_function(params ...int) {
	var slice []int
	_ = slice
	slice = params
}
