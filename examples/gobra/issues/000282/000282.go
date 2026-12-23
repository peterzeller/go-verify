// Ported from the Gobra test regressions/issues/000282.gobra.

package issue282

func variadic_function(params ...int) {
	var slice []int
	_ = slice
	slice = params
}
