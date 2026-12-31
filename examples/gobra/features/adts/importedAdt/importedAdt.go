// Ported from the Gobra test regressions/features/adts/importedAdt.gobra.

package importedAdt

// Exercises the member surface of an ADT declared in another package:
// constructors, destructors, discriminators, pattern matches, and clause types.
func test1() {

}

// gobra-diff[code]: Gobra declares `func test2(ghost x defs.Tree)`.
// gobra-diff[code]: `_ = y` is added, because Go rejects unused variables.
func test2() {
	var y int
	_ = y
}

// gobra-diff[code]: `_ = q` is added, because Go rejects unused variables.
func test3() {
	var q int
	_ = q
}

// gobra-diff[code]: Gobra declares `func test4(ghost l defs.Leaf)`.
func test4() {

}
