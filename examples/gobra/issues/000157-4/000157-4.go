// Ported from the Gobra test regressions/issues/000157-4.gobra.

package main

func main() {
	// Previous versions would cause the following declaration and assignments to crash Gobra
	var k int64 = 64
	_ = k
	k, y := 1, 0
	_ = y
	// The following two lines suffer from the exact same problem as the previous ones
	// but it uses a short variable declaration instead
	l := int64(2)
	_ = l
	l, z := 1, 19
	_ = z
	l, m := 4294967296+1, 19
	_ = m
}
