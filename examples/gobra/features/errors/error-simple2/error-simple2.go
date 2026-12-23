// Ported from the Gobra test regressions/features/errors/error-simple2.gobra.

package pkg

// redeclare built-in interface error:
type error interface {
	Test() int
}

func foo(e error) int {
	// this works since Go/Gobra will pick up the error interface declaration in this file
	return e.Test()
}
