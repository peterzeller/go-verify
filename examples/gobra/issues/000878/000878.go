// Ported from the Gobra test regressions/issues/000878.gobra.

package issue878

type Path struct {
	length int
}

type Struct struct {
	New func() Path
}

// gobra-diff[code]: `_ = tmp` is added, because Go rejects unused variables.
func test() {
	tmp := Struct{New: func() (p Path) {
		return Path{}
	}}
	_ = tmp
}
