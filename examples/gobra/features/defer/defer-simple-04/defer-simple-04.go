// Ported from the Gobra test regressions/features/defer/defer-simple-04.gobra.

package main

// gobra-diff[code]: Gobra has `ghost defer fold Mem(&x)`.
func f() (r *int) {
	x := 2
	return &x
}

func main() {}
