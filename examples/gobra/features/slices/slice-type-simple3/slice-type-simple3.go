// Ported from the Gobra test regressions/features/slices/slice-type-simple3.gobra.

package pkg

// slices can be compared with ghost equality (===)
func foo(s []int, t []int) {

}

type Comp interface {
	m() int
}

// gobra-diff[code]: Gobra has `return c1 === c2`.
func bar1(c1 Comp, c2 Comp) bool {
	return c1 == c2
}

// gobra-diff[code]: Gobra has `return c1 !== c2`.
func bar2(c1 Comp, c2 Comp) bool {
	return c1 != c2
}
