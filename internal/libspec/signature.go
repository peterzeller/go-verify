package libspec

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
)

// lookup finds the declared function or method and binds the header's type
// parameters to those of the library object.
func (p *parser) lookup(decl *ast.FuncDecl, pos token.Pos) (*types.Func, map[string]*types.TypeParam) {
	pkg := guard.Ptr(p.ctx.pkg)
	name := guard.Ptr(decl.Name).Name
	ft := guard.Ptr(decl.Type)
	if decl.Recv == nil {
		obj, ok := pkg.Scope().Lookup(name).(*types.Func)
		if !ok || obj == nil {
			p.ctx.reject(pos, "%s.%s is not a function", pkg.Path(), name)
		}
		return obj, p.typeParams(ft.TypeParams, signature(obj).TypeParams(), pos)
	}
	if len(decl.Recv.List) != 1 {
		p.ctx.reject(pos, "expected one receiver")
	}
	base := guard.Ptr(guard.At(decl.Recv.List, 0)).Type
	if star, ok := base.(*ast.StarExpr); ok && star != nil {
		base = star.X
	}
	id, ok := base.(*ast.Ident)
	if !ok || id == nil {
		p.ctx.reject(pos, "a receiver names a non-generic type of the package")
	}
	tn, ok := pkg.Scope().Lookup(id.Name).(*types.TypeName)
	if !ok || tn == nil {
		p.ctx.reject(pos, "%s.%s is not a type", pkg.Path(), id.Name)
	}
	named, ok := types.Unalias(tn.Type()).(*types.Named)
	if !ok || named == nil || named.TypeParams().Len() != 0 {
		p.ctx.reject(pos, "a receiver names a non-generic type of the package")
	}
	var obj *types.Func
	if iface, ok := named.Underlying().(*types.Interface); ok && iface != nil {
		for i := range iface.NumMethods() {
			if m := iface.Method(i); m.Name() == name {
				obj = m
			}
		}
	} else {
		for i := range named.NumMethods() {
			if m := named.Method(i); m.Name() == name {
				obj = m
			}
		}
	}
	if obj == nil {
		p.ctx.reject(pos, "%s has no method %s", tn.Name(), name)
	}
	if want := pkg.Path() + "." + tn.Name() + "." + name; canonical(obj) != want {
		p.ctx.reject(pos, "%s is declared as %s", want, canonical(obj))
	}
	return obj, p.typeParams(ft.TypeParams, signature(obj).TypeParams(), pos)
}

func signature(obj *types.Func) *types.Signature {
	return guard.Ptr(guard.As[*types.Signature](obj.Type()))
}

func (p *parser) typeParams(list *ast.FieldList, actual *types.TypeParamList, pos token.Pos) map[string]*types.TypeParam {
	out := map[string]*types.TypeParam{}
	var all []*ast.Ident
	if list != nil {
		for _, f := range list.List {
			all = append(all, guard.Ptr(f).Names...)
		}
	}
	for i, n := range all {
		if i >= actual.Len() {
			p.ctx.reject(pos, "too many type parameters")
		}
		out[guard.Ptr(n).Name] = actual.At(i)
	}
	if len(all) != actual.Len() {
		p.ctx.reject(pos, "expected %d type parameters", actual.Len())
	}
	return out
}

// sameSignature rejects a header that differs from the declaration.
func (p *parser) sameSignature(decl *ast.FuncDecl, sig *types.Signature, params map[string]*types.TypeParam, pos token.Pos) {
	r := resolver{p.ctx, params, pos}
	ft := guard.Ptr(decl.Type)
	if list := ft.TypeParams; list != nil {
		for _, f := range list.List {
			f = guard.Ptr(f)
			for _, n := range f.Names {
				name := guard.Ptr(n).Name
				want := r.constraint(f.Type)
				if tp := params[name]; tp == nil || !types.Identical(want, tp.Constraint()) {
					p.ctx.reject(pos, "constraint of type parameter %s differs from the declaration", name)
				}
			}
		}
	}
	if recv := decl.Recv; recv != nil {
		want := r.typ(guard.Ptr(guard.At(recv.List, 0)).Type)
		if r := sig.Recv(); r == nil || !types.Identical(want, r.Type()) {
			p.ctx.reject(pos, "receiver differs from the declaration")
		}
	}
	in, variadic := r.fields(ft.Params, true)
	out, _ := r.fields(ft.Results, false)
	if variadic != sig.Variadic() || !identical(in, sig.Params()) || !identical(out, sig.Results()) {
		p.ctx.reject(pos, "signature differs from the declaration %s", sig)
	}
}

func identical(xs []types.Type, ys *types.Tuple) bool {
	if len(xs) != ys.Len() {
		return false
	}
	for i, x := range xs {
		if i >= ys.Len() || !types.Identical(x, ys.At(i).Type()) {
			return false
		}
	}
	return true
}

// resolver turns header syntax into types. Every method returns a
// non-nil type or rejects the specification.
type resolver struct {
	ctx    context
	params map[string]*types.TypeParam
	pos    token.Pos
}

func (r resolver) fields(list *ast.FieldList, params bool) ([]types.Type, bool) {
	var out []types.Type
	variadic := false
	if list == nil {
		return nil, false
	}
	for i, f := range list.List {
		f = guard.Ptr(f)
		if e, ok := f.Type.(*ast.Ellipsis); ok && e != nil {
			if !params || i != len(list.List)-1 || len(f.Names) > 1 {
				r.ctx.reject(r.pos, "misplaced variadic parameter")
			}
			variadic = true
			out = append(out, types.NewSlice(r.typ(e.Elt)))
			continue
		}
		typ := r.typ(f.Type)
		for range names(f) {
			out = append(out, typ)
		}
	}
	return out, variadic
}

func (r resolver) object(e ast.Expr) types.Object {
	pkg := guard.Ptr(r.ctx.pkg)
	switch x := e.(type) {
	case *ast.Ident:
		if x == nil {
			return nil
		}
		if tp := r.params[x.Name]; tp != nil {
			return tp.Obj()
		}
		if obj := pkg.Scope().Lookup(x.Name); obj != nil {
			return obj
		}
		return types.Universe.Lookup(x.Name)
	case *ast.SelectorExpr:
		if x == nil {
			return nil
		}
		if id, ok := x.X.(*ast.Ident); ok && id != nil && x.Sel != nil {
			if dep := r.ctx.imports[id.Name]; dep != nil {
				return dep.Scope().Lookup(guard.Ptr(x.Sel).Name)
			}
		}
	}
	return nil
}

// typ resolves Go type syntax in the scope of the library package, the
// file's imports and the bound type parameters.
func (r resolver) typ(e ast.Expr) types.Type {
	guard.Depth()
	switch x := e.(type) {
	case *ast.Ident, *ast.SelectorExpr:
		if tn, ok := r.object(x).(*types.TypeName); ok && tn != nil {
			return tn.Type()
		}
	case *ast.ParenExpr:
		if x != nil {
			return r.typ(x.X)
		}
	case *ast.StarExpr:
		if x != nil {
			return types.NewPointer(r.typ(x.X))
		}
	case *ast.ArrayType:
		if x == nil {
			break
		}
		elem := r.typ(x.Elt)
		if x.Len == nil {
			return types.NewSlice(elem)
		}
		if lit, ok := x.Len.(*ast.BasicLit); ok && lit != nil && lit.Kind == token.INT {
			if n, err := strconv.ParseInt(lit.Value, 0, 64); err == nil && n >= 0 {
				return types.NewArray(elem, n)
			}
		}
	case *ast.MapType:
		if x != nil {
			return types.NewMap(r.typ(x.Key), r.typ(x.Value))
		}
	case *ast.ChanType:
		if x == nil {
			break
		}
		dir := types.SendRecv
		switch x.Dir {
		case ast.SEND:
			dir = types.SendOnly
		case ast.RECV:
			dir = types.RecvOnly
		}
		return types.NewChan(dir, r.typ(x.Value))
	case *ast.FuncType:
		if x == nil || x.TypeParams != nil {
			break
		}
		in, variadic := r.fields(x.Params, true)
		out, _ := r.fields(x.Results, false)
		return types.NewSignatureType(nil, nil, nil, tuple(in), tuple(out), variadic)
	case *ast.InterfaceType:
		if x != nil && (x.Methods == nil || len(x.Methods.List) == 0) {
			return types.NewInterfaceType(nil, nil).Complete()
		}
	case *ast.StructType:
		if x != nil && (x.Fields == nil || len(x.Fields.List) == 0) {
			return types.NewStruct(nil, nil)
		}
	case *ast.IndexExpr:
		if x != nil {
			return r.instance(x.X, []ast.Expr{x.Index})
		}
	case *ast.IndexListExpr:
		if x != nil {
			return r.instance(x.X, x.Indices)
		}
	}
	r.ctx.reject(r.pos, "unsupported type syntax in a header for %s", guard.Ptr(r.ctx.pkg).Path())
	return nil
}

func tuple(ts []types.Type) *types.Tuple {
	vars := make([]*types.Var, 0, len(ts))
	for _, t := range ts {
		vars = append(vars, types.NewParam(token.NoPos, nil, "", t))
	}
	return types.NewTuple(vars...)
}

func (r resolver) instance(base ast.Expr, args []ast.Expr) types.Type {
	t := r.typ(base)
	var targs []types.Type
	for _, a := range args {
		targs = append(targs, r.typ(a))
	}
	inst, err := types.Instantiate(nil, t, targs, true)
	if err != nil {
		r.ctx.reject(r.pos, "invalid instantiation: %v", err)
	}
	return inst
}

// A constraint is an interface type or a union of possibly approximate
// terms, as in [S ~[]E, E any].
func (r resolver) constraint(e ast.Expr) types.Type {
	switch e.(type) {
	case *ast.UnaryExpr, *ast.BinaryExpr:
	default:
		if t := r.typ(e); types.IsInterface(t) {
			return t
		}
	}
	var terms []*types.Term
	r.union(e, &terms)
	iface := types.NewInterfaceType(nil, []types.Type{types.NewUnion(terms)})
	iface.MarkImplicit()
	return iface.Complete()
}

func (r resolver) union(e ast.Expr, out *[]*types.Term) {
	guard.Depth()
	switch x := e.(type) {
	case *ast.BinaryExpr:
		if x != nil && x.Op == token.OR {
			r.union(x.X, out)
			r.union(x.Y, out)
			return
		}
	case *ast.UnaryExpr:
		if x != nil && x.Op == token.TILDE {
			*out = append(*out, types.NewTerm(true, r.typ(x.X)))
			return
		}
	}
	*out = append(*out, types.NewTerm(false, r.typ(e)))
}
