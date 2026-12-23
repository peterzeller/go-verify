// Ported from the Gobra test regressions/issues/000878.gobra.

package issue878

type Path struct {
	length int
}

type Struct struct {
	New func() Path
}

func test() {
	tmp := Struct{New: func() (p Path) {
		return Path{}
	}}
	_ = tmp
}
