// Ported from the Gobra test regressions/features/defunc/adt-mpred-clash.gobra.

package main

type T struct{}

func adtLiteralIsNotRewritten() {

}

// gobra-diff[code]: Gobra declares `func mpredConstructorStillWorks() (ghost res pred())`.
// gobra-diff[code]: `_ = t` is added, because Go rejects unused variables.
// gobra-diff[code]: the last `return` is added, because Go requires it.
// gobra-diff[code]: Gobra has `return T.Leaf{t}`.
func mpredConstructorStillWorks() {
	t := T{}
	_ = t
	// `T.Leaf{}` is still a predicate constructor.
	return
}

func main() {}
