package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A place is the variable or value field that owns a buffer. Its identity
// survives SSA rebinding and is independent of the current allocation.
type bufferPlace struct {
	root   types.Object
	fields []int
}

func (p *bufferPlace) value(env *valueEnv) ir.Value {
	if p == nil {
		guard.Reject("missing buffer place")
	}
	val := env.values[p.root]
	for _, i := range p.fields {
		val = project(val, i, guard.Field(val.Type, i).Type())
	}
	return val
}

func (p *bufferPlace) name() string {
	if p == nil || p.root == nil {
		guard.Reject("missing buffer owner")
	}
	name, t := p.root.Name(), p.root.Type()
	for _, i := range p.fields {
		f := guard.Field(t, i)
		name += "." + f.Name()
		t = f.Type()
	}
	return name
}

// Only zero-initialized value records and proven private slice bindings
// acquire places. Traversal stops at every pointer or map.
func (v *valueBuilder) registerBuffers(obj types.Object) {
	if v.buffers[obj] != nil {
		return
	}
	var visit func(types.Type, []int)
	visit = func(t types.Type, path []int) {
		guard.Depth()
		switch u := t.Underlying().(type) {
		case *types.Slice:
			v.buffers[obj] = append(v.buffers[obj], &bufferPlace{obj, slices.Clone(path)})
		case *types.Struct:
			for i := range u.NumFields() {
				visit(u.Field(i).Type(), append(path, i))
			}
		}
	}
	visit(obj.Type(), nil)
}

func (v *valueBuilder) place(e ast.Expr) *bufferPlace {
	base, fields := fieldPath(e)
	id, ok := base.(*ast.Ident)
	if !ok {
		return nil
	}
	places := v.buffers[v.info.ObjectOf(id)]
	if len(places) == 0 {
		return nil
	}
	var path []int
	for _, sel := range fields {
		field := v.info.Selections[sel]
		if field == nil || field.Kind() != types.FieldVal {
			return nil
		}
		index := field.Index()
		if len(index) != 1 {
			return nil
		}
		path = append(path, index[0])
	}
	slices.Reverse(path)
	for _, p := range places {
		if slices.Equal(path, guard.Ptr(p).fields) {
			return p
		}
	}
	return nil
}

func (v *valueBuilder) requireLive(e ast.Expr, env *valueEnv) *bufferPlace {
	p := v.place(e)
	if p != nil && env.moved[p] {
		v.reject(e, "use of moved buffer "+p.name()+". Reinitialize it before use")
	}
	return p
}

// Both the guard-false exit and break use the same exit continuation.
// Keep the set of available outer places stable at every loop boundary.
func (v *valueBuilder) checkLoopOwners(env *valueEnv) {
	entry := guard.Ptr(v.active).entry
	for obj := range entry.values {
		if obj == nil {
			guard.Reject("missing variable in loop scope")
		}
		for _, p := range v.buffers[obj] {
			if env.moved[p] != entry.moved[p] {
				fail(unsupported, v.fs.PositionFor(obj.Pos(), false), "restore ownership of %s before leaving the loop body", p.name())
			}
		}
	}
}

func privateBuffer(value ir.Value) ir.Value {
	return boolNode(ir.PrivateBuffer{Slice: value})
}

// Binding a new descriptor transfers the unique right to use the backing.
// Go still copies a slice header, so an old name must stay inaccessible
// until it is independently initialized again.
func (v *valueBuilder) moveBuffer(dst ast.Expr, op token.Token, src *bufferPlace, val ir.Value, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	if dst == nil {
		return v.finish(val, env)
	}
	if id, ok := ast.Unparen(dst).(*ast.Ident); ok && id != nil && op == token.DEFINE {
		if obj := v.info.Defs[id]; obj != nil && id.Name != "_" {
			v.registerBuffers(obj)
		}
	}
	target := v.place(dst)
	if target == nil {
		v.reject(dst, "expected a local slice buffer or owned field")
	}
	if src != nil {
		env.moved[src] = true
	}
	delete(env.moved, target)
	update := replaceFields(env.values[target.root], target.fields, val)
	return v.bind(env, target.root, update, next)
}

func sharedResult(sig *types.Signature) bool {
	for result := range sig.Results().Variables() {
		if hasResource(result.Type()) {
			return true
		}
	}
	return false
}

func emptyRecord(info *types.Info, x ast.Expr) bool {
	lit, ok := ast.Unparen(x).(*ast.CompositeLit)
	if !ok || len(lit.Elts) != 0 {
		return false
	}
	_, record := guard.Underlying(info.TypeOf(lit)).(*types.Struct)
	return record
}

// Propose a guarantee for the callee to prove, even if a caller is
// generated first. A local of unknown origin may be a borrowed view.
func (s *source) resultOwnership(b *binding, p *ir.Contract) ir.ResultOwnership {
	fn := b.fn
	if fn == nil || fn.Body == nil || b.sig.Results().Len() != 1 {
		return ir.NoOwnership
	}
	result := resultType(b.sig)
	if ir.IsPointer(result) {
		return s.pointerOwnership(b)
	}
	if _, ok := guard.Underlying(result).(*types.Slice); !ok {
		return ir.NoOwnership
	}
	if p.Writable() {
		if types.Identical(guard.Var(b.sig.Params(), p.WriteParam()).Type(), result) {
			return ir.PreserveOwnership
		}
		return ir.NoOwnership
	}
	private := map[types.Object]bool{}
	fresh := func(x ast.Expr) bool {
		_, builtin := builtinCall(&s.info, x)
		if builtin == "make" || emptyRecord(&s.info, x) {
			return true
		}
		id, ok := fieldBase(x).(*ast.Ident)
		return ok && private[s.info.ObjectOf(id)]
	}
	// A stub with no return does not propose a private result, even if a
	// caller explicitly permits assuming its contract.
	ownership := ir.NoOwnership
	for n := range ast.Preorder(fn.Body) {
		switch x := n.(type) {
		case *ast.ValueSpec:
			values := x.Values
			for i, name := range x.Names {
				private[s.info.Defs[name]] = len(values) == 0 || len(values) == len(x.Names) && i < len(values) && fresh(values[i])
			}
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				if id, ok := x.Lhs[0].(*ast.Ident); ok {
					private[s.info.Defs[id]] = fresh(x.Rhs[0])
				}
			}
		case *ast.ReturnStmt:
			if len(x.Results) != 1 {
				return ir.NoOwnership
			}
			value := x.Results[0]
			if c, name := builtinCall(&s.info, value); c != nil && name == "append" && len(c.Args) > 0 {
				value = c.Args[0]
			}
			if !fresh(value) {
				return ir.NoOwnership
			}
			ownership = ir.OwnedResult
		}
	}
	return ownership
}

// A helper returns the Go result and, on writes, the caller's old view.
// For an exclusive move there is no remaining observer of the old view.
func (v *valueBuilder) bufferCall(dst ast.Expr, op token.Token, e ast.Expr, env *valueEnv, next func() ir.Cmd) (ir.Cmd, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	if _, ok := guard.Underlying(v.info.TypeOf(c)).(*types.Slice); !ok {
		return nil, false
	}
	name, args := v.callee(c)
	if name == "" {
		return nil, false
	}
	seq := callSequence{direct: c, bufferCall: true}
	val := v.call(c, name, args, env, &seq)
	if seq.owned {
		return seq.before(v.moveBuffer(dst, op, seq.transfer, val, env, next)), true
	}
	if dst == nil {
		return seq.before(v.finish(val, env)), true
	}
	return seq.before(v.assign(dst, op, val, env, next)), true
}
