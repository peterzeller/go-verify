// Ported from the Gobra test regressions/features/termination/termination-import-members/foo/foo.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so pure_foo_function, pure_foo_method, foo_function, foo_method are capitalized here.

package foo

type Foo struct{}

func Pure_foo_function() bool {
	return Pure_foo_function()
}

func (foo Foo) Pure_foo_method() bool {
	return foo.Pure_foo_method()
}

func Foo_function() bool {
	// :: ExpectedOutput(function_termination_error)
	return Foo_function()
}

func (foo Foo) Foo_method() bool {
	// :: ExpectedOutput(function_termination_error)
	return foo.Foo_method()
}
