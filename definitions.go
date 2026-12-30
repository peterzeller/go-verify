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
	if sf.shared != nil || sf.path == "" {
		return sf.shared
	}
	// Since modulePart escapes "_", no function has a module of this name.
	name := "Definitions_" + modulePart(strings.TrimSuffix(filepath.Base(sf.path), ".goverify"))
	file := &ir.DefinitionFile{Module: "Generated." + packageKey(s.root, s.outputDir(), name)}
	sf.shared = file
	var decls []*declaration
	// A definition can name an error that the function using it assumes.
	assumes := map[string]token.Position{}
	for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
		d := guard.Ptr(sf.decls[name])
		maps.Copy(assumes, d.assumes)
		if d.body != nil {
			decls = append(decls, d)
		}
	}
	empty := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	l := newLogic(s, &binding{sig: empty, concrete: empty, spec: sf, d: &declaration{assumes: assumes}}, false)
	for _, d := range decls {
		// A contract that uses an invalid definition reports it.
		var def *ir.Definition
		if diagnose(func() { def = l.define(d) }).status == 0 {
			file.Defs = append(file.Defs, def)
		}
	}
	return file
}

// shrinking finds the parameter whose size ends the recursion: every
// recursive call passes a part of it, or a smaller number. This only selects
// the measure. The generated definition checks at each call that the measure
// decreases.
func shrinking(def *ir.Definition, pos token.Position) int {
	var calls []ir.Recursion
	ir.Contains(def.Body, func(v ir.Value) bool {
		if call, ok := v.Node.(ir.Recursion); ok {
			calls = append(calls, call)
		}
		return false
	})
	for i, p := range def.Params {
		if !slices.ContainsFunc(calls, func(call ir.Recursion) bool { return !smaller(guard.At(call.Args, i), ir.Bound(p.ID)) }) {
			return i
		}
	}
	fail(unsupported, pos, "can't see why the recursion of %s ends; every recursive call must pass a shorter part of the same parameter, such as s[1:], or a smaller number, such as n-1", def.Name)
	return 0
}

// smaller recognizes s[a:b], n-1 and n/2, also when they are nested.
func smaller(v ir.Value, param ir.Bound) bool {
	is := func(x ir.Value) bool {
		if m, ok := x.Node.(ir.Mathematical); ok && ir.IsNatural(m.X.Type) {
			x = m.X
		}
		p, ok := x.Node.(ir.Bound)
		return ok && p == param || smaller(x, param)
	}
	switch x := v.Node.(type) {
	case ir.ContentsSlice:
		return is(x.X)
	case ir.Reslice:
		return is(x.X)
	case ir.Mathematical:
		return smaller(x.X, param)
	case ir.ToNatural:
		return smaller(x.X, param)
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
