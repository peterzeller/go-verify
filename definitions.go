package main

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Definitions are elaborated twice. Each contract elaborates those it uses,
// which reports errors where they matter. A contract file also has one
// module with all of its definitions, so that proofs about different
// functions, and the lemmas they import, refer to the same constants.

// definitionFile returns the shared definitions of a contract file. Shipped
// contracts belong to no project and have none.
func (s *source) definitionFile(sf *specFile) *ir.DefinitionFile {
	file := s.definitionModule(sf)
	if file == nil || sf.elaborated {
		return file
	}
	s.mathematics()
	sf.elaborated = true
	for _, t := range sf.types {
		if t.alias == nil && diagnose(func() { s.declareType(t) }).status == 0 {
			_, whole := t.formal()
			file.Types = append(file.Types, whole)
		}
	}
	var decls []*definedName
	// A definition can name an error that the function using it assumes.
	assumes := map[string]token.Position{}
	for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
		d := guard.Ptr(sf.decls[name])
		maps.Copy(assumes, d.assumes)
		if d.body != nil {
			decls = append(decls, &definedName{d, sf, s})
		}
	}
	empty := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	l := newLogic(s, &binding{sig: empty, concrete: empty, spec: sf, d: &declaration{assumes: assumes}}, false)
	for _, d := range decls {
		// A contract that uses an invalid definition reports it.
		var def *ir.Definition
		if diagnose(func() { def = l.define(d, d.d.formalTypes()) }).status == 0 {
			file.Defs = append(file.Defs, def)
		}
	}
	return file
}

// definitionModule is the same file before its definitions are elaborated.
func (s *source) definitionModule(sf *specFile) *ir.DefinitionFile {
	if sf.shared == nil && sf.path != "" {
		// Since modulePart escapes "_", no function has a module of this name.
		name := "Definitions_" + modulePart(strings.TrimSuffix(filepath.Base(sf.path), ".goverify"))
		sf.shared = &ir.DefinitionFile{Module: "Generated." + packageKey(s.root, s.outputDir(), name)}
	}
	return sf.shared
}

// shrinking finds the parameter whose size ends the recursion: every
// recursive call passes a part of it, or a smaller number. This only selects
// the measure. The generated definition checks at each call that the measure
// decreases.
func shrinking(def *ir.Definition, pos token.Position) int {
	var calls []ir.Recursion
	var matches []ir.Match
	ir.Contains(def.Body, func(v ir.Value) bool {
		switch x := v.Node.(type) {
		case ir.Recursion:
			calls = append(calls, x)
		case ir.Match:
			matches = append(matches, x)
		}
		return false
	})
	for i, p := range def.Params {
		// The parts that a switch takes out of the parameter are smaller. An
		// outer switch comes first.
		sizes := parts{ir.Bound(p.ID): false}
		for _, m := range matches {
			if sizes.is(m.X) {
				for _, c := range m.Cases {
					for _, v := range c.Vars {
						if types.Identical(v.Type, p.Type) {
							sizes[ir.Bound(v.ID)] = true
						}
					}
				}
			}
		}
		if !slices.ContainsFunc(calls, func(call ir.Recursion) bool { return !sizes.smaller(guard.At(call.Args, i)) }) {
			return i
		}
	}
	fail(unsupported, pos, "can't see why the recursion of %s ends; every recursive call must pass a shorter part of the same parameter, such as s[1:] or a field of t, or a smaller number, such as n-1", def.Name)
	return 0
}

// parts are a parameter and the variables for parts of it, for which the value
// is true.
type parts map[ir.Bound]bool

// is recognizes the parameter and what is smaller.
func (known parts) is(x ir.Value) bool {
	if m, ok := x.Node.(ir.Mathematical); ok && ir.IsNatural(m.X.Type) {
		x = m.X
	}
	if p, ok := x.Node.(ir.Bound); ok {
		_, ok := known[p]
		return ok
	}
	return known.smaller(x)
}

// smaller recognizes s[a:b], n-1, n/2 and t.left, also when they are nested.
func (known parts) smaller(v ir.Value) bool {
	is := known.is
	switch x := v.Node.(type) {
	case ir.Bound:
		return known[x]
	case ir.Component:
		return types.Identical(v.Type, x.X.Type) && is(x.X)
	case ir.ContentsSlice:
		return is(x.X)
	case ir.Reslice:
		return is(x.X)
	case ir.Mathematical:
		return known.smaller(x.X)
	case ir.ToNatural:
		return known.smaller(x.X)
	case ir.Binary:
		return reduces(x.Op, x.Y) && is(x.X)
	case ir.MathBinary:
		return reduces(x.Op, x.Y) && is(x.X)
	}
	return false
}

func reduces(op token.Token, by ir.Value) bool {
	for {
		m, ok := by.Node.(ir.Mathematical)
		if !ok {
			break
		}
		by = m.X
	}
	least := constant.MakeInt64(1)
	switch op {
	case token.SUB:
	case token.QUO:
		least = constant.MakeInt64(2)
	default:
		return false
	}
	var n constant.Value
	switch x := by.Node.(type) {
	case ir.Const:
		n = x.V
	case ir.Number:
		n = x.N
	}
	return n != nil && n.Kind() == constant.Int && constant.Compare(n, token.GEQ, least)
}
