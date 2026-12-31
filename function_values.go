package main

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A function value holds the function that it calls and the variables that this
// captures, just as an interface value holds a dynamic type and a value of it.
// A contract for a function type is an interface contract with one method, and
// the implement blocks stand in the contracts of the functions.

// closure is the type of what a function value holds: a struct with a field
// for each captured variable.
func (s *source) closure(f *function) *types.Named {
	if f.closure == nil {
		var fields []*types.Var
		s.localsOf(f)
		params := s.fullSignature(f, f.captures).Params()
		for i := range f.captures {
			p := guard.Var(params, i)
			fields = append(fields, types.NewField(p.Pos(), s.pkg, strings.TrimSuffix(p.Name(), ".addr"), p.Type(), false))
		}
		name := types.NewTypeName(f.Pos(), s.pkg, ir.ClosurePrefix+f.key, nil)
		f.closure = types.NewNamed(name, types.NewStruct(fields, nil), nil)
	}
	return f.closure
}

// closureFunction finds the function of a closure type.
func (s *source) closureFunction(t types.Type) *function {
	named, ok := t.(*types.Named)
	if !ok {
		return nil
	}
	key, ok := strings.CutPrefix(named.Obj().Name(), ir.ClosurePrefix)
	if f := s.functions[key]; ok && f != nil && f.closure == named {
		return f
	}
	return nil
}

// signatureOfFunction is the Go type of a function as a value.
func (s *source) signatureOfFunction(f *function) *types.Signature {
	if f.lit != nil {
		return guard.Expect[types.Signature](s.info.TypeOf(f.lit))
	}
	return guard.Expect[types.Func](s.info.Defs[f.decl.Name]).Signature()
}

// captureNames gives the captured variables their Go names, for a closure v.
func (s *source) captureNames(f *function, v ir.Value) map[string]ir.Value {
	st := s.closure(f).Underlying().(*types.Struct)
	out := map[string]ir.Value{}
	for i, c := range f.captures {
		x := project(v, i, st.Field(i).Type())
		if r, ok := v.Node.(ir.Record); ok {
			x = guard.At(r.Fields, i)
		}
		if c.ref {
			x = ir.Value{Type: c.obj.Type(), Node: ir.Deref{Root: x}}
		}
		out[st.Field(i).Name()] = x
	}
	return out
}

// receiver is the value that a method or function with a block is called on.
func (b *implementation) receiver(params *types.Tuple) ir.Value {
	if b.fn == nil {
		return ir.Value{Type: b.typ, Node: ir.Input(0)}
	}
	fields := make([]ir.Value, len(b.fn.captures))
	for i := range fields {
		fields[i] = ir.Value{Type: guard.Var(params, i).Type(), Node: ir.Input(i)}
	}
	return ir.Value{Type: b.typ, Node: ir.Record{Fields: fields}}
}

// functionBlocks registers the implement blocks in the contracts of functions.
func (s *source) functionBlocks(t *interfaces, sf *specFile) {
	for _, d := range sf.implementing {
		f := s.functions[d.name.text]
		c := s.closure(f)
		tag, _ := typeTag(c)
		name := strings.ReplaceAll(f.key, ".", "'")
		if d.memory != nil {
			t.memories[tag] = &typeMemory{d.memory, sf, c, name, tag, f}
		}
		for _, block := range d.implements {
			b := &implementation{implementDecl: block, src: s, contract: s.contractNamed(sf, block.contract.text), spec: sf, fn: f, own: d, typ: c, name: name, tag: tag}
			b.key = specKey(f.key+"."+functionMethod, block.contract.text)
			s.addBlock(t, b)
		}
	}
}

// valueContracts notes which contracts in a file have implement blocks. A
// contract with nothing else than these makes no promise of its own: the body
// is only checked against the blocks.
func (s *source) valueContracts(sf *specFile, f *function, d *declaration, key string) {
	if d.memory != nil && len(d.implements) == 0 {
		fail(invalid, d.memory.pos, "memory says what a function value owns, so it needs an implement block")
	}
	if len(d.implements) > 0 {
		if d.spec != "" {
			fail(unsupported, d.implements[0].contract.pos, "an implement block in a named specification")
		}
		if f.decl != nil && f.decl.Recv != nil {
			fail(unsupported, d.implements[0].contract.pos, "a method can't be used as a function value, so an implement block has no effect here")
		}
		sf.implementing = append(sf.implementing, d)
		if sf.implemented == nil {
			sf.implemented = map[string][]string{}
		}
		for _, b := range d.implements {
			sf.implemented[f.key] = append(sf.implemented[f.key], specKey(f.key, b.contract.text))
		}
		if !d.promises() {
			delete(sf.decls, key)
			sf.specKeys[f.key] = slices.DeleteFunc(sf.specKeys[f.key], func(k string) bool { return k == key })
		}
	}
	for _, lit := range f.literals {
		if inner := sf.decls[specKey(lit.key, d.spec)]; inner != nil {
			s.valueContracts(sf, lit, inner, specKey(lit.key, d.spec))
		}
	}
}

func (d *declaration) promises() bool {
	return slices.ContainsFunc(d.clauses(), func(c clauseList) bool { return len(c.exprs) > 0 })
}

// literalKey names the contract of a literal inside a function, whose own
// contract has the given name.
func (s *source) literalKey(name string, lit *function) string {
	_, spec, _ := strings.Cut(name, "@")
	if d := s.specFor(s.goFile(lit)).decls[name]; d != nil && d.block != nil {
		spec = d.literalSpec
	}
	return specKey(lit.key, spec)
}

// usedContract finds the uses clause of a caller that chooses the contract of
// f. The clause is d.uses[clause]. The name of an interface contract of another
// package has two parts, so uses T.M.lib.C is d.uses["T.M.lib"].
func (s *source) usedContract(caller *function, d *declaration, f *function) (clause, key string, ok bool) {
	if d == nil || len(d.uses) == 0 {
		return "", "", false
	}
	sf := s.specFor(s.goFile(caller))
	called := f.src.specFor(f.src.goFile(f))
	implemented := func(name string) string {
		c := s.contractNamed(sf, name)
		if c == nil {
			return ""
		}
		for _, key := range called.implemented[f.key] {
			_, spelled, _ := strings.Cut(key, "@")
			if m := called.decls[key]; m != nil && m.block != nil && m.block.contract == c || f.src.contractNamed(called, spelled) == c {
				return key
			}
		}
		return ""
	}
	for _, spelling := range s.spellings(sf, f) {
		if use, found := d.uses[spelling]; found {
			key := specKey(f.key, use.text)
			if called.decls[key] == nil {
				key = cmp.Or(implemented(use.text), key)
			}
			return spelling, key, true
		}
		for _, alias := range slices.Sorted(maps.Keys(sf.imports.packages)) {
			clause := spelling + "." + alias
			if use, found := d.uses[clause]; found {
				if key := implemented(alias + "." + use.text); key != "" {
					return clause, key, true
				}
			}
		}
	}
	return "", "", false
}

// calledContract picks the contract for a direct call of a function. The caller
// has the contract d with the given name, or none. A function with several
// implement blocks and nothing else needs a choice.
func (s *source) calledContract(caller *function, name string, d *declaration, f *function) (key string, several bool) {
	if _, key, ok := s.usedContract(caller, d, f); ok {
		return key, false
	}
	switch {
	case f.lit != nil: // the contract of a literal is part of the contract that calls it
		key = s.literalKey(name, f)
	case d == nil || s.safety && s.starts(caller):
		// Inferred callers have no uses clauses. Pick the same safety contract
		// as the project traversal for each local helper. A package contract in
		// safety mode starts what this traversal checks.
		return f.src.safetyKey(f), false
	default:
		key = f.key
	}
	sf := f.src.specFor(f.src.goFile(f))
	if list := sf.implemented[f.key]; sf.decls[key] == nil && key == f.key && len(list) > 0 && f.implementing(sf) {
		return list[0], len(list) > 1
	}
	return key, false
}

func (f *function) implementing(sf *specFile) bool {
	return slices.ContainsFunc(sf.implementing, func(d *declaration) bool { return d.name.text == f.key })
}

// functionCall recognizes a call of a function value that is not known here.
func (v *valueBuilder) functionCall(c *ast.CallExpr) *interfaceMethod {
	return v.unknownCall(v.fn, c)
}

func (s *source) unknownCall(in *function, c *ast.CallExpr) *interfaceMethod {
	fun := ast.Unparen(c.Fun)
	tv := s.info.Types[fun]
	if tv.Type == nil || tv.IsType() || tv.IsBuiltin() || s.literalAt(in, fun) != nil {
		return nil
	}
	sig, ok := underlying(tv.Type).(*types.Signature)
	if !ok {
		return nil
	}
	name := functionMethod
	switch x := fun.(type) {
	case *ast.Ident:
		name = x.Name
		if _, declared := s.info.Uses[x].(*types.Func); declared {
			return nil
		}
	case *ast.SelectorExpr:
		name = x.Sel.Name
		if _, declared := s.info.Uses[x.Sel].(*types.Func); declared {
			return nil
		}
	case *ast.IndexExpr, *ast.IndexListExpr:
		if s.instance(fun) {
			return nil
		}
	}
	return &interfaceMethod{name: name, recv: tv.Type, fn: types.NewFunc(token.NoPos, s.pkg, functionMethod, sig), value: fun}
}

// instance reports whether an index expression instantiates a generic function.
func (s *source) instance(x ast.Expr) bool {
	var id *ast.Ident
	switch y := x.(type) {
	case *ast.IndexExpr:
		id, _ = ast.Unparen(y.X).(*ast.Ident)
	case *ast.IndexListExpr:
		return true
	}
	_, ok := s.info.Uses[id].(*types.Func)
	return id != nil && ok
}

// abstractCall recognizes a call whose body isn't known: that of an interface
// method or of a function value.
func (v *valueBuilder) abstractCall(c *ast.CallExpr) *interfaceMethod {
	if m := v.dispatched(c); m != nil {
		m.name = v.typeName(v.spec, m.recv) + "." + m.fn.Name()
		return m
	}
	return v.functionCall(c)
}

// captured reports whether an expression is a captured variable that never
// changes. The value of the function then contains it.
func (v *valueBuilder) capturedValue(x ast.Expr) bool {
	id, ok := x.(*ast.Ident)
	return ok && slices.ContainsFunc(v.fn.captures, func(c capture) bool { return c.obj == v.info.Uses[id] && !c.ref })
}

// functionValue translates a function literal or the name of a function that
// is used as a value. What it captures matters only if a contract says
// something about it.
func (v *valueBuilder) functionValue(x ast.Expr, f *function, t types.Type) ir.Value {
	c := v.closure(f)
	tag, _ := typeTag(c)
	inside := ir.Value{Type: types.NewStruct(nil, nil), Node: ir.Record{}}
	if slices.ContainsFunc(v.interfaces().blocks, func(b *implementation) bool { return b.fn == f }) {
		inside = ir.Value{Type: c, Node: ir.Record{Fields: v.captureArguments(x, f.captures)}}
	}
	return ir.Value{Type: t, Node: ir.Box{Tag: tag, X: inside}}
}

// functionNamed translates the name of a declared function.
func (v *valueBuilder) functionNamed(x ast.Expr, t types.Type) (ir.Value, bool) {
	var id *ast.Ident
	switch y := x.(type) {
	case *ast.Ident:
		id = y
	case *ast.SelectorExpr:
		id = y.Sel
	default:
		return ir.Value{}, false
	}
	fn, ok := v.info.Uses[id].(*types.Func)
	if !ok {
		return ir.Value{}, false
	}
	sig := fn.Signature()
	switch f := v.byObject[fn]; {
	case sig.Recv() != nil:
		v.reject(x, "method used as a function value; write a function literal that calls it")
	case fn.Pkg() != v.pkg:
		v.reject(x, "function of another package used as a value; write a function literal that calls it")
	case sig.TypeParams().Len() > 0 || f == nil:
		v.reject(x, "generic function used as a value; write a function literal that calls it")
	default:
		return v.functionValue(x, f, t), true
	}
	return ir.Value{}, false
}
