// Ported from the Gobra test regressions/features/termination/termination-import-interface/foo/foo.gobra.

package foo

type Foo interface {
	PureFn() bool
	Fn() bool
}
