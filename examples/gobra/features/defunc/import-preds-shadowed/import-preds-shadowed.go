// Ported from the Gobra test regressions/features/defunc/import-preds-shadowed.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so x is capitalized here.

package pkg

import "github.com/peterzeller/go-verify/examples/gobra/features/defunc/includes/shadowed"

// `shadowed.Foo{42}` is a struct literal of an imported type. Even though the current
// package has a local predicate named `Foo`, `shadowed.Foo` lives entirely in the imported
// package's namespace and is *not* a predicate, so the literal must remain a composite
// literal.
func makeFoo() (res shadowed.Foo) {
	return shadowed.Foo{42}
}

// `shadowed.Bar{1}` is an imported fpredicate constructor; it should be rewritten.
func usesImportedPred() {
	panic("abstract: the Gobra test assumes this contract")
}

// `Foo{1}` references the *local* `Foo` predicate; it should also be rewritten.
func usesLocalPred() {
	panic("abstract: the Gobra test assumes this contract")
}
