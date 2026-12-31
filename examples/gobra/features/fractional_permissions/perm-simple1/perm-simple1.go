// Ported from the Gobra test regressions/features/fractional_permissions/perm-simple1.gobra.

package main

func test1(i *int) {
	return
}

func test2(i *int) int {
	return *i
}

func test3(i *int) int {
	return *i
}

func test4(i *int, v int) {
	*i = v
}

func test5(i *int, v int) {
	*i = v
}

// gobra-diff[code]: `_ = m4` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `ghost var m5 perm = 1/2`.
func test6() {
	// the following is interpreted as an int expression (the default type when no type is provided).
	// as such, it yields the value `0`
	m4 := 1/2 + 1/2
	_ = m4
}

func test7() {

}

func test8() {

}

// behaviour consistent with Viper: the subexpressions of the following perm expression
// are treated as integer expressions and not as perms
func test9(i *int) {

}

func main() {}
