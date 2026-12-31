// Ported from the Gobra test regressions/features/defunc/includes/shadowed_mpred/shadowed_mpred.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so x is capitalized here.

package shadowed_mpred

// Exposed struct type.
type T struct {
	X int
}

// `Holder` carries a method predicate that *also* happens to be named `T`. This is legal
// Go-level naming: types and methods live in different namespaces, so `T` (the struct) and
// `Holder.T` (the mpredicate) can coexist within the same package.
type Holder struct{}
