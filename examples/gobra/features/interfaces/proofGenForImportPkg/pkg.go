// Ported from the Gobra test regressions/features/interfaces/proofGenForImportPkg/pkg.gobra.

package proofGenForImportPkg

// this setup failed in an earlier version of Gobra because LibraryFn's postcondition uses an auxiliary function to
// constrain the return value. This auxiliary function specifies for each implementation of the interface, what the
// return value will be given that the dynamic type is of said implementation. In this specification, the implementation
// proof of the given implementation is called. Not generating the implementation proof (for in this case SomeInterface)
// results in an exception while constructing the Viper AST because the call references an inexistent function.
// It is thus important that implementation proofs are generated for all missing ones not just in the current package
// but also in imported and used packages.
type ImplPkgState struct {
	Itf SomeInterface
}

type SomeInterface interface {
	GetValue() (res int)
	SomeProperty(val int) bool
}

type SomeImplementation struct{}

var _ SomeInterface = *new(*SomeImplementation)

func (impl *SomeImplementation) GetValue() (res int) {
	return 42
}

func (impl *SomeImplementation) SomeProperty(val int) bool {
	return val == 42
}

func (s *ImplPkgState) LibraryFn() (res int) {
	return s.Itf.GetValue()
}
