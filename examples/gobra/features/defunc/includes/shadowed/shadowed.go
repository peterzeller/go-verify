// Ported from the Gobra test regressions/features/defunc/includes/shadowed/shadowed.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so x is capitalized here.

package shadowed

// `Foo` is a struct type. Importantly, the importing package below also declares a local
// predicate named `Foo`, so the predicate-constructor rewrite must not rely on the local
// namespace when disambiguating `shadowed.Foo{...}`.
type Foo struct {
	X int
}
