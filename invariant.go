package main

import (
	"fmt"
	"go/token"
	"go/types"
	"os"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A resolved type invariant is one boolean formula over a value of the
// struct type, Input(0). Each field name denotes the field of that value.
//
// The formula is type-checked here. Folding, unfolding and enforcement
// are not part of GV.Mem yet, so no proof assumes an invariant.
type resolvedInvariant struct {
	typ  *types.Named
	pos  token.Position
	text []string
	pred ir.Value
}

func (s *source) resolveInvariants(sf *specFile) {
	for _, t := range sf.invariants {
		t = guard.Ptr(t)
		tn, ok := s.pkg.Scope().Lookup(t.name.text).(*types.TypeName)
		if !ok || tn == nil || tn.IsAlias() {
			fail(invalid, t.name.pos, "no matching Go type %s in package %s", t.name.text, s.pkg.Name())
		}
		named, ok := tn.Type().(*types.Named)
		if !ok || named == nil || named.TypeParams().Len() != 0 {
			fail(unsupported, t.name.pos, "type invariants require a non-generic named type")
		}
		st, ok := named.Underlying().(*types.Struct)
		if !ok || st == nil {
			fail(invalid, t.name.pos, "type invariants require a struct type, %s is %s", t.name.text, named.Underlying())
		}
		if s.invariants[tn] != nil {
			fail(invalid, t.name.pos, "duplicate invariant declaration for %s", t.name.text)
		}
		self := types.NewVar(0, s.pkg, "$self", named)
		boolean := types.NewVar(0, s.pkg, "", guard.Predeclared(types.Bool))
		sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(self), types.NewTuple(boolean), false)
		b := &binding{name: t.name.text, sig: sig, concrete: sig, d: &declaration{name: t.name}, spec: sf}
		l := newLogic(s, b, false)
		input := ir.Value{Type: named, Node: ir.Input(0)}
		for i := range st.NumFields() {
			f := st.Field(i)
			if f.Name() == "_" {
				continue
			}
			l.names[f.Name()] = ir.Value{Type: f.Type(), Node: ir.Select{X: input, Field: i}}
		}
		s.invariants[tn] = &resolvedInvariant{typ: named, pos: t.name.pos, text: t.text, pred: l.clauses(t.clauses)}
	}
}

// Report each declared invariant once per package, with its status.
func (s *source) showInvariants(verbose bool) int {
	count := 0
	for _, file := range s.files {
		// Single-function overrides need only the selected sidecars.
		// Avoid requiring a file for every other declaration in the package.
		if s.override != "" {
			if _, err := os.Lstat(s.contractPath(guard.Ptr(file))); os.IsNotExist(err) {
				continue
			}
		}
		for _, t := range s.specFor(guard.Ptr(file)).invariants {
			t = guard.Ptr(t)
			for _, text := range t.text {
				count++
				if verbose {
					fmt.Printf("Invariant %s.%s %s (type-checked, not yet enforced or assumed)\n", s.pkg.Path(), t.name.text, text)
				}
			}
		}
	}
	return count
}
