// Ported from the Gobra test regressions/features/defer/defer-simple-04.gobra.

package main

func f() (r *int) {
	x := 2
	return &x
}

func main() {}
