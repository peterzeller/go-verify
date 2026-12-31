// Ported from the Gobra test regressions/features/termination/termination-import-members/main.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so pure_foo_function, pure_foo_method, foo_function, foo_method are capitalized here.

package termination

import f "github.com/peterzeller/go-verify/examples/gobra/features/termination/termination-import-members/foo"

func test() {
	foo := f.Foo{}
	f.Pure_foo_function()
	foo.Pure_foo_method()
	f.Foo_function()
	foo.Foo_method()
}
