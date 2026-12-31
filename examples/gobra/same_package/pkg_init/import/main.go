// Ported from the Gobra test same_package/pkg_init/import/main.go.

package main

import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/concfib"
import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/fib"

var x int = valX()

// I am not super happy with having implicit free preconditions (which are sound) for
// this function (it is inconsistent with the design of main, where we
// must provide the preconditions for main). Nonetheless, having to provide
// a spec (including termination measures) for this function is a bit excessive.
// An alternative would be to change the encoding for main.
func init() {
	// this function is checked to be mayInit
	foo()
	// this one is not checked for mayInit, it is imported.
	y := fib.Fib(3)
	assert(fib.FibSpec(0) == 1)
	assert(fib.FibSpec(1) == 1)
	assert(fib.FibSpec(2) == 2)
	assert(fib.FibSpec(3) == 3)
	assert(y == 3)
	_ = y
	assert(x == 10)
}

func Test() {
	x := concfib.FibV1(3)
	assert(concfib.FibSpec(0) == 1)
	assert(concfib.FibSpec(1) == 1)
	assert(concfib.FibSpec(2) == 2)
	assert(concfib.FibSpec(3) == 3)
	assert(x == 3)
	_ = x
}

// gobra-diff[code]: added: `concfib.AcquireDupPkgInv()`.
func TestOpenDupInv() {
	concfib.AcquireDupPkgInv()
}

// Must be marked with `mayInit`, otherwise Gobra throws an error in the declaration
// of `x`. `mayInit` signals that a method might be called from the static initializer
// of the package in which it is declared, and thus, it is not allowed to assume any
// of its invariants. Notice that this is an implementation detail! This fact is not
// considered part of the public interface of the function (if there is one). However,
// we provide this detail with the function spec because we currently do not have any
// systematic way of adding annotations regarding implementation details to Gobra.
func valX() (r int) {
	return 10
}

// termination is necessary, otherwise `foo` cannot be
// called from the static initializer.
func foo() {

}

// We check that no interface methods are annotated with mayInit.
type I interface {
	m()
}

// the following precondition is checked to follow from all the non-duplicable
// package invariants of all direct imports:
func main() {
	x := fib.Fib(3)
	assert(fib.FibSpec(0) == 1)
	assert(fib.FibSpec(1) == 1)
	assert(fib.FibSpec(2) == 2)
	assert(fib.FibSpec(3) == 3)
	assert(x == 3)
	_ = x
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
