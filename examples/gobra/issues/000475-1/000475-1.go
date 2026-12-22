// Ported from the Gobra test regressions/issues/000475-1.gobra.

package main

func main() {
	t1 := T{1}
	// fmt.Println(t1) // 1
	assert(t1.i == 1)
	t1.inc()
	// fmt.Println(t1) // 2
	assert(t1.i == 2)
	t2 := T{1}
	t2.g()
	assert(t2.i == 1)
}

type T struct {
	i int
}

func (t *T) inc() {
	t.i += 1
}

func f(t T) {
	t.inc()
}

// This did not work before PR #483, despite Gobra not complaining about it.
func (t T) g() {
	t.inc()
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
