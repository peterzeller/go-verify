// Ported from the Gobra test regressions/features/defunc/adt-mpred-clash.gobra.

package main

type T struct{}

func adtLiteralIsNotRewritten() {

}

func mpredConstructorStillWorks() {
	t := T{}
	_ = t
	// `T.Leaf{}` is still a predicate constructor.
	return
}

func main() {}
