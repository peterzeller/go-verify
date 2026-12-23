package main

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/token"
	"go/types"
	"slices"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type importSpec struct {
	alias, path string
	pos         token.Position
}
type opaqueDecl struct {
	ref    *typeRef
	fields []param
	pos    token.Position
}
type externalDecl struct {
	qualifier string
	method    bool
	d         *declaration
}

// key matches functionKey of the declared Go function.
func (decl externalDecl) key() string {
	d := guard.Ptr(decl.d)
	if !decl.method {
		return d.name.text
	}
	ref := guard.Ptr(guard.At(d.params, 0).ref)
	if ref.pointer {
		ref = guard.Ptr(ref.elem)
	}
	return ref.name + "." + d.name.text
}

// Declarations are file-local. Match against the packages and symbols from
// the checked Go build, never against a call's spelling or a second importer.
// The shipped library supplies what the file leaves undeclared. A shipped
// file describes its own package, so its declarations need no qualifier.
type externalScope struct {
	imports   []importSpec
	opaques   []opaqueDecl
	contracts []externalDecl
	packages  map[string]*types.Package
	models    map[*types.TypeName]*types.Pointer
	names     map[*types.Func]string
	helpers   map[string]*ir.Contract
	origins   map[string]string // file of each contract taken from the library
	library   *contractLibrary
	shipped   bool
}

func (p *parser) importSpec(scope *externalScope) {
	var alias string
	if p.cur().tok == token.IDENT {
		alias = p.name().text
	}
	lit := p.pop()
	path, err := strconv.Unquote(lit.text)
	if lit.tok != token.STRING || err != nil || path == "" {
		fail(invalid, lit.pos, "expected a quoted import path")
	}
	scope.imports = append(scope.imports, importSpec{alias, path, lit.pos})
}

func (p *parser) opaqueSpec(scope *externalScope) {
	d := opaqueDecl{pos: p.cur().pos, ref: p.typeRef()}
	p.want("{")
	seen := map[string]bool{}
	for !p.eat("}") {
		field := p.name()
		if seen[field.text] {
			fail(invalid, field.pos, "duplicate model field %s", field.text)
		}
		seen[field.text] = true
		d.fields = append(d.fields, param{name: field.text, ref: p.typeRef()})
		p.eat(";")
	}
	scope.opaques = append(scope.opaques, d)
}

func (sf *specFile) lookupType(pkg *types.Package, ref *typeRef) types.Object {
	ref = guard.Ptr(ref)
	if ref.qualifier != "" {
		if imported := sf.imports.packages[ref.qualifier]; imported != nil && token.IsExported(ref.name) {
			return imported.Scope().Lookup(ref.name)
		}
		return nil
	}
	if obj := pkg.Scope().Lookup(ref.name); obj != nil {
		return obj
	}
	return types.Universe.Lookup(ref.name)
}

func (s *source) resolveImports(sf *specFile) {
	x := &sf.imports
	if len(x.imports)+len(x.opaques)+len(x.contracts) == 0 {
		return
	}
	packages := make(map[string]*types.Package)
	models := make(map[*types.TypeName]*types.Pointer)
	names := make(map[*types.Func]string)
	helpers := make(map[string]*ir.Contract)
	x.packages, x.models, x.names, x.helpers, x.origins = packages, models, names, helpers, map[string]string{}
	for _, imp := range x.imports {
		imports := s.pkg.Imports()
		i := slices.IndexFunc(imports, func(pkg *types.Package) bool { return pkg.Path() == imp.path })
		var pkg *types.Package
		if i >= 0 && i < len(imports) && imp.path != "unsafe" {
			pkg = imports[i]
		} else if imp.path == "math" {
			// Contracts compare floats by their bits, even if the code
			// doesn't use the package.
			loaded, err := importer.ForCompiler(token.NewFileSet(), "source", nil).Import(imp.path)
			must(err)
			pkg = loaded
		} else {
			fail(invalid, imp.pos, "expected a direct Go import of %q", imp.path)
		}
		name := imp.alias
		if name == "" {
			name = pkg.Name()
		}
		if packages[name] != nil {
			fail(invalid, imp.pos, "duplicate import name %s", name)
		}
		packages[name] = pkg
	}
	for _, d := range x.opaques {
		obj, model := s.resolveOpaque(sf, d)
		models[obj] = model
	}
	// Shipped declarations are resolved on use.
	if !x.shipped {
		for _, decl := range x.contracts {
			s.declareExternal(sf, decl)
		}
	}
}

func (s *source) declareExternal(sf *specFile, decl externalDecl) {
	key, fn, contract := s.resolveExternal(sf, decl)
	sf.imports.helpers[key], sf.imports.names[fn] = contract, key
}

func (s *source) resolveOpaque(sf *specFile, d opaqueDecl) (*types.TypeName, *types.Pointer) {
	ref := guard.Ptr(d.ref)
	x := &sf.imports
	if (ref.qualifier == "") != x.shipped {
		fail(invalid, d.pos, "opaque requires an imported type such as scanner.Scanner")
	}
	obj, ok := sf.lookupType(s.pkg, ref).(*types.TypeName)
	if !ok || obj.IsAlias() {
		fail(invalid, d.pos, "expected an exported named struct for opaque %s.%s", ref.qualifier, ref.name)
	}
	named, ok := obj.Type().(*types.Named)
	if _, st := obj.Type().Underlying().(*types.Struct); !ok || !st || named.TypeParams().Len() != 0 {
		fail(unsupported, d.pos, "opaque requires a non-generic struct")
	}
	if x.models[obj] != nil {
		fail(invalid, d.pos, "duplicate opaque declaration for %s", named)
	}
	var fields []*types.Var
	for _, f := range d.fields {
		tn, ok := sf.lookupType(s.pkg, f.ref).(*types.TypeName)
		if !ok || !scalar(tn.Type()) {
			fail(invalid, d.pos, "expected a basic type for model field %s", f.name)
		}
		fi := types.NewField(token.NoPos, s.pkg, f.name, tn.Type(), false)
		fields = append(fields, fi)
	}
	// The hidden component distinguishes states with identical visible
	// observations. A deterministic call oracle may still return different
	// tokens for scanners with the same remaining count.
	// Include the nominal Go type in the field identity. This keeps
	// same-shaped models distinct even in file-local predicates.
	fields = append(fields, types.NewField(token.NoPos, obj.Pkg(), "$"+obj.Name(), guard.Predeclared(types.String), false))
	return obj, types.NewPointer(types.NewStruct(fields, nil))
}

func (s *source) resolveExternal(sf *specFile, decl externalDecl) (string, *types.Func, *ir.Contract) {
	x := &sf.imports
	d := guard.Ptr(decl.d)
	if (decl.qualifier == "") != x.shipped {
		fail(invalid, d.name.pos, "extern func requires a qualified imported function or receiver such as strings.Cut")
	}
	pkg := x.packages[decl.qualifier]
	if x.shipped {
		pkg = s.pkg
	}
	if pkg == nil {
		fail(invalid, d.name.pos, "unknown import %s", decl.qualifier)
	}
	var obj types.Object
	if decl.method {
		declared := guard.Ptr(guard.At(d.params, 0).ref)
		ref := declared
		if ref.pointer {
			ref = guard.Ptr(ref.elem)
		}
		tn, ok := sf.lookupType(s.pkg, ref).(*types.TypeName)
		if !ok {
			fail(invalid, d.name.pos, "unknown receiver %s.%s", ref.qualifier, ref.name)
		}
		var receiver types.Type = tn.Type()
		if declared.pointer {
			receiver = types.NewPointer(receiver)
		}
		method, path, _ := types.LookupFieldOrMethod(receiver, false, s.pkg, d.name.text)
		if len(path) == 1 {
			obj = method
		}
	} else {
		obj = pkg.Scope().Lookup(d.name.text)
	}
	fn, ok := obj.(*types.Func)
	if !ok || fn == nil || fn.Pkg() != pkg || !fn.Exported() {
		fail(invalid, d.name.pos, "expected an exported function or direct method %s.%s", decl.qualifier, d.name.text)
	}
	sig := fn.Signature()
	if sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0 || sig.Variadic() {
		fail(unsupported, d.name.pos, "generic or variadic external function")
	}
	if recv := sig.Recv(); recv != nil {
		if _, ok := recv.Type().Underlying().(*types.Interface); ok {
			fail(unsupported, d.name.pos, "external interface dispatch")
		}
	}
	key := fmt.Sprintf("external %s.%s", pkg.Path(), functionKey(fn))
	if x.helpers[key] != nil {
		fail(invalid, d.name.pos, "duplicate %s", key)
	}
	concrete := withReceiver(sig)
	b := &binding{name: key, sig: concrete, concrete: concrete, d: d, spec: sf}
	if decl.method {
		b.method = fn
	}
	s.bindContract(b, d.name.pos)
	contract := s.signature(b)
	contract.Extern = true
	s.attachContract(b, contract)
	return key, fn, contract
}

func (x *externalScope) model(t types.Type) *types.Pointer {
	if t == nil {
		return nil
	}
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok {
		return nil
	}
	return x.modelOf(named.Obj())
}

// A model declared in the file replaces the shipped one.
func (x *externalScope) modelOf(obj *types.TypeName) *types.Pointer {
	if model := x.models[obj]; model != nil {
		return model
	}
	return x.library.model(obj)
}

// Only direct input pointers can use an abstract model. Keep the concrete
// signature for Go object identity and assignment checks in the body.
func (sf *specFile) modelSignature(b *binding) *types.Signature {
	sig := b.concrete
	params := make([]*types.Var, sig.Params().Len())
	for i := range params {
		p := guard.Var(sig.Params(), i)
		params[i] = p
		t := p.Type()
		if model := sf.imports.model(t); model != nil {
			t = model
		} else if sf.imports.containsOpaque(t) {
			fail(unsupported, b.d.name.pos, "opaque types require a direct pointer input")
		}
		if t != p.Type() || b.fn == nil {
			params[i] = types.NewVar(p.Pos(), p.Pkg(), guard.At(b.d.params, i).name, t)
		}
	}
	for r := range sig.Results().Variables() {
		if sf.imports.containsOpaque(r.Type()) {
			fail(unsupported, b.d.name.pos, "returning opaque values")
		}
	}
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), sig.Results(), false)
}

// Include the observations in the manifest. The Lean product by itself
// forgets field names and the concrete imported type.
type opaqueInput struct {
	Parameter, Type string
	Observations    []string
}

func (b *binding) opaqueInputs() []opaqueInput {
	return b.spec.imports.opaqueInputs(b.concrete)
}

func (x *externalScope) opaqueInputs(sig *types.Signature) []opaqueInput {
	var inputs []opaqueInput
	for p := range sig.Params().Variables() {
		model := x.model(p.Type())
		if model == nil {
			continue
		}
		input := opaqueInput{Parameter: p.Name(), Type: p.Type().String()}
		st := guard.Expect[types.Struct](model.Elem())
		for i := 0; i < st.NumFields()-1; i++ { // omit the hidden state
			f := guard.Field(st, i)
			input.Observations = append(input.Observations, f.Name()+" "+f.Type().String())
		}
		inputs = append(inputs, input)
	}
	return inputs
}

// A write may coexist with a read-only opaque handle of a different
// nominal type. No concrete mutable substructure is visible through it.
// sharedWrites returns the parameters whose contents a contract must read
// in a definite state, because the function writes through another one.
func (b *binding) sharedWrites() map[int]bool {
	params := b.sig.Params()
	shared, slices := 0, true
	for p := range params.Variables() {
		if hasResource(p.Type()) {
			shared++
			slice, ok := p.Type().Underlying().(*types.Slice)
			slices = slices && ok && scalar(slice.Elem())
		}
	}
	if b.d.write == "" || shared < 2 || slices || b.distinctHandles() {
		return nil
	}
	out := map[int]bool{}
	for i := 0; i < params.Len(); i++ {
		if p := params.At(i); hasResource(p.Type()) && p.Name() != b.d.write {
			out[i] = true
		}
	}
	return out
}

// checkOverlap rejects written parameters that may lie inside the memory of
// another one. The heap model gives each variable an object of its own: two
// pointers are equal or refer to disjoint variables. Go also has pointers to
// a field or an element, which a caller outside the model could pass.
func (b *binding) checkOverlap(p *ir.Contract) {
	params := b.sig.Params()
	// contents collects the types stored in the memory below a type.
	var contents func(t types.Type, stored bool, out *[]types.Type)
	contents = func(t types.Type, stored bool, out *[]types.Type) {
		guard.Depth()
		if stored {
			*out = append(*out, t)
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				contents(f.Type(), stored, out)
			}
		case *types.Pointer:
			contents(u.Elem(), true, out)
		case *types.Slice:
			contents(u.Elem(), true, out)
		case *types.Map:
			contents(u.Elem(), true, out)
		}
	}
	for i := 0; i < params.Len(); i++ {
		for j := i + 1; j < params.Len(); j++ {
			x, y := params.At(i), params.At(j)
			if !hasResource(x.Type()) || !hasResource(y.Type()) {
				continue
			}
			a, okA := x.Type().Underlying().(*types.Pointer)
			c, okC := y.Type().Underlying().(*types.Pointer)
			if okA && okC && types.Identical(a.Elem().Underlying(), c.Elem().Underlying()) && !hasResource(a.Elem()) {
				continue // the same variable or disjoint ones
			}
			var below, other []types.Type
			contents(x.Type(), false, &below)
			contents(y.Type(), false, &other)
			for _, s := range below {
				for _, t := range other {
					if types.Identical(s.Underlying(), t.Underlying()) {
						fail(unsupported, b.d.name.pos, "written memory of %s and %s may overlap, as both contain %s", x.Name(), y.Name(), s)
					}
				}
			}
		}
	}
}

func (b *binding) distinctHandles() bool {
	seen := map[*types.Pointer]bool{}
	params := b.sig.Params()
	for i := 0; i < params.Len(); i++ {
		p := params.At(i)
		if !hasResource(p.Type()) {
			continue
		}
		model := b.spec.imports.model(guard.Var(b.concrete.Params(), i).Type())
		if model == nil || seen[model] {
			return false
		}
		seen[model] = true
	}
	return true
}

func (v *valueBuilder) opaqueInput(e ast.Expr, env *valueEnv) ir.Value {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if val, ok := env.values[v.info.ObjectOf(id)]; ok && val.Type == v.spec.imports.model(v.info.TypeOf(id)) {
			return val
		}
	}
	v.reject(e, "expected a direct opaque input")
	return ir.Value{}
}

func (x *externalScope) enumConstant(c *types.Const) bool {
	t, ok := types.Unalias(c.Type()).(*types.Named)
	if !ok || !c.Exported() || c.Pkg() != t.Obj().Pkg() || basicInfo(t)&types.IsInteger == 0 {
		return false
	}
	for _, pkg := range x.packages {
		if c.Pkg() == pkg {
			return true
		}
	}
	return false
}

// An opaque declaration models a borrowed handle, never a concrete
// record copied by value or embedded inside a larger snapshot.
func (x *externalScope) containsOpaque(t types.Type) bool {
	seen := map[types.Type]bool{}
	var visit func(types.Type) bool
	visit = func(t types.Type) bool {
		guard.Depth()
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		if named, ok := t.(*types.Named); ok && x.modelOf(named.Obj()) != nil {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return visit(u.Elem())
		case *types.Slice:
			return visit(u.Elem())
		case *types.Map:
			return visit(u.Key()) || visit(u.Elem())
		case *types.Struct:
			for field := range u.Fields() {
				if visit(field.Type()) {
					return true
				}
			}
		}
		return false
	}
	return visit(t)
}

// describe names an assumed contract and, for a shipped one, its file.
func (x *externalScope) describe(key string) string {
	if file := x.origins[key]; file != "" {
		return key + " (" + file + ")"
	}
	return key
}
