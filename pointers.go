package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A pointer is an ordinary value: copies refer to the same object and every
// read or store goes to the heap. Lean checks the shares, so the translator
// tracks no aliases. A local whose address is taken lives in a heap object
// of its own from its declaration on, and its environment entry reads it.

// addressed finds the locals and parameters whose address the body takes,
// with & or by calling a pointer method on a variable.
func (v *valueBuilder) addressed(fn *ast.FuncDecl) map[types.Object]bool {
	out := map[types.Object]bool{}
	add := func(x ast.Expr) {
		if id, ok := ast.Unparen(x).(*ast.Ident); ok {
			if obj, ok := v.info.Uses[id].(*types.Var); ok && obj.Parent() != v.pkg.Scope() {
				out[obj] = true
			}
		}
	}
	loopVariables := map[types.Object]bool{}
	for n := range ast.Preorder(fn.Body) {
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				add(x.X)
			}
		case *ast.CallExpr:
			if recv := v.implicitAddress(x); recv != nil {
				add(recv)
			}
		case *ast.ForStmt:
			if init, ok := x.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
				for _, lhs := range init.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						loopVariables[v.info.Defs[id]] = true
					}
				}
			}
		}
	}
	for obj := range out {
		pos := v.fs.PositionFor(obj.Pos(), false)
		if loopVariables[obj] {
			// Go copies it into a new variable for each iteration.
			fail(unsupported, pos, "address of loop variable %s", obj.Name())
		}
		if v.spec.imports.model(obj.Type()) != nil || obj == v.writable {
			fail(unsupported, pos, "address of borrowed parameter %s", obj.Name())
		}
	}
	return out
}

// implicitAddress returns the operand x of a call x.M() that passes &x.
func (v *valueBuilder) implicitAddress(c *ast.CallExpr) ast.Expr {
	f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := v.info.Selections[f]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 || ir.IsPointer(sel.Recv()) {
		return nil
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok || !ir.IsPointer(guard.Ptr(fn.Signature().Recv()).Type()) {
		return nil
	}
	return f.X
}

// address translates &x for a variable x in a heap object.
func (v *valueBuilder) address(x ast.Expr, env *valueEnv) ir.Value {
	if id, ok := ast.Unparen(x).(*ast.Ident); ok {
		if cell, ok := env.values[v.info.ObjectOf(id)].Node.(ir.Deref); ok {
			return cell.Root
		}
	}
	v.reject(x, "address of a field, element or package variable")
	return ir.Value{}
}

// allocate adds the object to the commands that run before the expression.
func (v *valueBuilder) allocate(at ast.Node, value ir.Value, seq *callSequence) ir.Value {
	if seq == nil {
		v.reject(at, "allocation in a conditionally evaluated operand, loop header or assignment target")
	}
	id := v.fresh()
	ptr := v.newObject(at, id, value)
	seq.calls = append(seq.calls, ptr)
	return ir.Value{Type: ptr.Type, Node: id}
}

func (v *valueBuilder) newObject(at ast.Node, id ir.Local, value ir.Value) ir.New {
	typ := types.NewPointer(value.Type)
	checkDataType(typ, v.position(at), true)
	if st, ok := guard.Underlying(value.Type).(*types.Struct); ok && st.NumFields() == 0 {
		// Pointers to distinct zero-size variables may be equal in Go.
		v.reject(at, "allocation of a zero-size variable")
	}
	return ir.New{ID: id, Type: typ, Value: value}
}

// declareCell gives a variable its own heap object with an initial value.
func (v *valueBuilder) declareCell(at ast.Node, obj types.Object, init ir.Value, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	id := v.fresh()
	cmd := v.newObject(at, id, ir.Value{Type: obj.Type(), Node: init.Node})
	v.program.LocalNames[id] = obj.Name() + ".addr"
	root := ir.Value{Type: cmd.Type, Node: id}
	env.values[obj] = ir.Value{Type: obj.Type(), Node: ir.Deref{Root: root}}
	cmd.Next = next()
	return cmd
}

// boxParameters copies each parameter and named result whose address is
// taken into an object of its own, as Go does on entry.
func (v *valueBuilder) boxParameters(fn *ast.FuncDecl, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	var boxed []types.Object
	for obj := range env.values {
		if v.boxed[obj] {
			boxed = append(boxed, obj)
		}
	}
	slices.SortFunc(boxed, func(a, b types.Object) int { return int(a.Pos() - b.Pos()) })
	var box func(int) ir.Cmd
	box = func(i int) ir.Cmd {
		if i == len(boxed) {
			return next()
		}
		obj := guard.At(boxed, i)
		return v.declareCell(fn, obj, env.values[obj], env, func() ir.Cmd { return box(i + 1) })
	}
	return box(0)
}

// heapPlace splits an assignable expression at its last pointer
// dereference. It returns the pointer, the value fields selected from the
// object and whether there is a dereference at all. A field of the directly
// written parameter stays with the threaded view.
func (v *valueBuilder) heapPlace(lhs ast.Expr, env *valueEnv) (ir.Value, []int, bool) {
	base, fields := fieldPath(lhs)
	var path []int
	for _, field := range fields {
		path = append(path, v.fieldIndex(field))
		parent := ast.Unparen(field.X)
		if !ir.IsPointer(v.info.TypeOf(parent)) {
			continue
		}
		if id, ok := parent.(*ast.Ident); ok && v.writable != nil && v.info.ObjectOf(id) == v.writable {
			return ir.Value{}, nil, false
		}
		slices.Reverse(path)
		v.requireWrite(parent)
		return v.expr(parent, env), path, true
	}
	slices.Reverse(path)
	switch x := base.(type) {
	case *ast.StarExpr:
		v.requireWrite(ast.Unparen(x.X))
		return v.expr(x.X, env), path, true
	case *ast.Ident:
		// A declaration of the variable itself is not a store.
		if obj := v.info.Uses[x]; obj != nil && v.boxed[obj] {
			return v.address(x, env), path, true
		}
	}
	return ir.Value{}, nil, false
}

// requireWrite reports a missing clause early. A store through an unchanged
// parameter can only be proved with a write borrow.
func (v *valueBuilder) requireWrite(ptr ast.Expr) {
	id, ok := ptr.(*ast.Ident)
	if !ok || v.boxed[v.info.Uses[id]] || len(v.origins.defs[v.info.Uses[id]]) != 0 {
		return
	}
	for i, borrow := 0, v.program.Borrows; i < v.concrete.Params().Len(); i++ {
		if v.concrete.Params().At(i) != v.info.Uses[id] {
			continue
		}
		if !slices.ContainsFunc(borrow, func(b ir.Borrow) bool { return b.Write && b.Param == i }) {
			v.reject(ptr, "store through "+id.Name+" requires borrows write("+id.Name+")")
		}
	}
}

// storeThrough writes a value to an object or to a field below it. A whole
// struct spans one location per field, so its value is computed first.
func (v *valueBuilder) storeThrough(at ast.Node, ptr ir.Value, path []int, rhs ir.Value, next func() ir.Cmd) ir.Cmd {
	elem := guard.Expect[types.Pointer](guard.Underlying(ptr.Type)).Elem()
	object := ir.Value{Type: elem, Node: ir.Deref{Root: ptr}}
	store := func(path []int, value ir.Value, next ir.Cmd) ir.Cmd {
		return ir.Store{Update: ir.StoreUpdate{Root: ptr, Replacement: replaceFields(object, path, value), Path: path}, Next: next}
	}
	st, ok := guard.Underlying(elem).(*types.Struct)
	if !ok || len(path) != 0 {
		return store(path, rhs, next())
	}
	if st.NumFields() == 0 {
		v.reject(at, "store of a zero-size value")
	}
	id := v.fresh()
	cmd := next()
	for i := st.NumFields() - 1; i >= 0; i-- {
		cmd = store([]int{i}, project(ir.Value{Type: elem, Node: id}, i, st.Field(i).Type()), cmd)
	}
	return ir.Bind{ID: id, RHS: rhs, Next: cmd}
}

// readsOperands reports whether the pointer or index of a store target
// depends on memory. The final dereference is the store itself.
func (v *valueBuilder) readsOperands(lhs ast.Expr) bool {
	switch x := ast.Unparen(lhs).(type) {
	case *ast.StarExpr:
		return v.readsMemory(x.X)
	case *ast.SelectorExpr:
		return v.readsOperands(x.X)
	case *ast.IndexExpr:
		return v.readsMemory(x.X) || v.readsMemory(x.Index)
	}
	return false
}

func (v *valueBuilder) boxedTarget(base ast.Expr) bool {
	id, ok := base.(*ast.Ident)
	return ok && v.boxed[v.info.Uses[id]]
}

// grantedPointers lists the other pointers in scope of a loop that this
// function may write: they come from its written parameters, from results
// that a call grants or from new objects. Lean checks this at the loop.
func (v *valueBuilder) grantedPointers(env *valueEnv) []ir.Value {
	var objs []types.Object
	for obj := range env.values {
		if len(v.origins.defs[obj]) != 0 && !v.boxed[obj] && !v.origins.privateObject(obj, map[types.Object]bool{}) &&
			v.grantedObject(obj, map[types.Object]bool{}) {
			objs = append(objs, obj)
		}
	}
	slices.SortFunc(objs, func(a, b types.Object) int { return int(a.Pos() - b.Pos()) })
	var out []ir.Value
	for _, obj := range objs {
		out = append(out, env.values[obj])
	}
	return out
}

func (v *valueBuilder) grantedObject(obj types.Object, seen map[types.Object]bool) bool {
	guard.Depth()
	if obj == nil || !ir.IsPointer(obj.Type()) || v.boxed[obj] || v.spec.imports.model(obj.Type()) != nil {
		return false
	}
	for i := range v.concrete.Params().Len() {
		if v.concrete.Params().At(i) == obj && !slices.ContainsFunc(v.program.Borrows, func(b ir.Borrow) bool {
			return b.Write && b.Param == i && len(b.Fields) == 0
		}) {
			return false
		}
	}
	if seen[obj] {
		return true
	}
	seen[obj] = true
	for _, def := range v.origins.defs[obj] {
		x := def.value
		if x == nil {
			return false
		}
		if v.origins.private(x, map[types.Object]bool{}) {
			continue
		}
		switch x := ast.Unparen(x).(type) {
		case *ast.Ident:
			if !v.grantedObject(v.info.ObjectOf(x), seen) {
				return false
			}
		case *ast.CallExpr:
			name, _ := v.callee(x)
			if _, never := v.d.unreachable[name]; name == "" || never {
				return false
			}
			if _, spec := v.helper(x, name); !slices.Contains(spec.Grants, def.result) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// readsMemory reports whether an operand depends on a stored value that a
// call might change.
func (v *valueBuilder) readsMemory(x ast.Expr) bool {
	for n := range ast.Preorder(x) {
		switch n := n.(type) {
		case *ast.StarExpr:
			return true
		case *ast.SelectorExpr:
			if ir.IsPointer(v.info.TypeOf(n.X)) {
				return true
			}
		case *ast.Ident:
			if v.boxed[v.info.Uses[n]] {
				return true
			}
		}
	}
	return false
}

// ownedPointers lists the pointers in scope of a loop to objects that this
// function allocated. A loop rule otherwise forgets that it may use them.
func (v *valueBuilder) ownedPointers(env *valueEnv) []ir.Value {
	var objs []types.Object
	for obj := range env.values {
		if v.boxed[obj] || v.origins.privateObject(obj, map[types.Object]bool{}) {
			objs = append(objs, obj)
		}
	}
	slices.SortFunc(objs, func(a, b types.Object) int { return int(a.Pos() - b.Pos()) })
	var out []ir.Value
	for _, obj := range objs {
		ptr := env.values[obj]
		if cell, ok := ptr.Node.(ir.Deref); ok && v.boxed[obj] {
			ptr = cell.Root
		}
		out = append(out, ptr)
	}
	return out
}

// containsView reports whether copies of a value share a slice or map. Copies of
// pointers need no such restriction.
func containsView(t types.Type) bool {
	guard.Depth()
	switch u := guard.Underlying(t).(type) {
	case *types.Map, *types.Slice:
		return true
	case *types.Struct:
		for field := range u.Fields() {
			if containsView(field.Type()) {
				return true
			}
		}
	}
	return false
}

// pointerOrigins records the right-hand sides assigned to each pointer
// variable of a function. A nil entry stands for a value of unknown origin.
type pointerOrigins struct {
	info *types.Info
	fn   *ast.FuncDecl
	defs map[types.Object][]pointerDef
	nils map[ast.Expr]types.Type // the pointer type that each nil operand takes
}

// typeNil records the pointer type of a nil operand from its destination.
// The Go type checker leaves such an operand untyped.
func (o *pointerOrigins) typeNil(x ast.Expr, t types.Type) {
	if x = ast.Unparen(x); t != nil && ir.IsPointer(t) && o.info.Types[x].IsNil() {
		o.nils[x] = t
	}
}

func (o *pointerOrigins) typeNils(n ast.Node) {
	switch x := n.(type) {
	case *ast.AssignStmt:
		if len(x.Lhs) == len(x.Rhs) {
			for i, rhs := range x.Rhs {
				o.typeNil(rhs, o.info.TypeOf(x.Lhs[i]))
			}
		}
	case *ast.ValueSpec:
		if x.Type != nil {
			for _, rhs := range x.Values {
				o.typeNil(rhs, o.info.TypeOf(x.Type))
			}
		}
	case *ast.CallExpr:
		sig, ok := o.info.TypeOf(x.Fun).(*types.Signature)
		if ok && !sig.Variadic() && sig.Params().Len() == len(x.Args) {
			for i, arg := range x.Args {
				o.typeNil(arg, sig.Params().At(i).Type())
			}
		}
	case *ast.CompositeLit:
		if t := o.info.TypeOf(x); t != nil {
			record, _ := t.Underlying().(*types.Struct)
			for i, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					o.typeNil(kv.Value, o.info.TypeOf(kv.Key))
				} else if record != nil && i < record.NumFields() {
					o.typeNil(elt, record.Field(i).Type())
				}
			}
		}
	}
}

// A pointerDef is an assignment to a pointer variable. The value is nil if
// it is unknown. A call with several results assigns the given one.
type pointerDef struct {
	value  ast.Expr
	result int
}

func originsOf(info *types.Info, fn *ast.FuncDecl) *pointerOrigins {
	o := &pointerOrigins{info, fn, map[types.Object][]pointerDef{}, map[ast.Expr]types.Type{}}
	assign := func(lhs, rhs ast.Expr, result int) {
		if id, ok := ast.Unparen(lhs).(*ast.Ident); ok {
			if obj := info.ObjectOf(id); obj != nil && ir.IsPointer(obj.Type()) {
				o.defs[obj] = append(o.defs[obj], pointerDef{rhs, result})
			}
		}
	}
	lists := func(lhs, rhs []ast.Expr) {
		for i, x := range lhs {
			if x == nil {
				continue
			}
			switch len(rhs) {
			case len(lhs):
				assign(x, rhs[i], 0)
			case 1:
				assign(x, rhs[0], i)
			default:
				assign(x, nil, 0)
			}
		}
	}
	for n := range ast.Preorder(fn.Body) {
		o.typeNils(n)
		switch x := n.(type) {
		case *ast.AssignStmt:
			lists(x.Lhs, x.Rhs)
		case *ast.RangeStmt:
			lists([]ast.Expr{x.Key, x.Value}, nil)
		case *ast.ValueSpec:
			for i, name := range x.Names {
				switch len(x.Values) {
				case 0:
					// The variable starts as nil.
				case len(x.Names):
					assign(name, x.Values[i], 0)
				default:
					assign(name, x.Values[0], i)
				}
			}
		case *ast.UnaryExpr:
			// The variable can also change through its address.
			if x.Op == token.AND {
				assign(x.X, nil, 0)
			}
		}
	}
	return o
}

// private reports whether a pointer expression is nil or refers to an
// object that this function allocates. Loops keep the ownership of such an
// object and a result returned from one is private. This is a proposal:
// Lean checks each use.
func (o *pointerOrigins) private(x ast.Expr, seen map[types.Object]bool) bool {
	guard.Depth()
	if x == nil {
		return false
	}
	x = ast.Unparen(x)
	if o.info.Types[x].IsNil() {
		return true
	}
	if _, name := builtinCall(o.info, x); name == "new" {
		return true
	}
	switch x := x.(type) {
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return false
		}
		switch ast.Unparen(x.X).(type) {
		case *ast.CompositeLit, *ast.Ident:
			return true
		}
	case *ast.Ident:
		return o.privateObject(o.info.ObjectOf(x), seen)
	}
	return false
}

func (o *pointerOrigins) privateObject(obj types.Object, seen map[types.Object]bool) bool {
	guard.Depth()
	body := o.fn.Body
	// A parameter comes from the caller. A named result starts as nil.
	if obj == nil || !ir.IsPointer(obj.Type()) {
		return false
	}
	if (obj.Pos() < body.Pos() || obj.Pos() >= body.End()) && !slices.Contains(o.results(), obj) {
		return false
	}
	if seen[obj] {
		return true
	}
	seen[obj] = true
	for _, def := range o.defs[obj] {
		if !o.private(def.value, seen) {
			return false
		}
	}
	return true
}

// pointerOwnership proposes that a function returns a private object if
// each return statement does. Returning only nil proposes nothing.
// results returns the named results of the function.
func (o *pointerOrigins) results() []types.Object {
	var out []types.Object
	if o.fn.Type.Results != nil {
		for _, f := range o.fn.Type.Results.List {
			for _, name := range f.Names {
				out = append(out, o.info.ObjectOf(name))
			}
		}
	}
	return out
}

func (s *source) pointerOwnership(b *binding) ir.ResultOwnership {
	origins := originsOf(&s.info, b.fn)
	ownership := ir.NoOwnership
	for n := range ast.Preorder(b.fn.Body) {
		if ret, ok := n.(*ast.ReturnStmt); ok {
			if named := origins.results(); len(ret.Results) == 0 && len(named) == 1 {
				if !origins.privateObject(named[0], map[types.Object]bool{}) {
					return ir.NoOwnership
				}
				ownership = ir.OwnedResult
				continue
			}
			if len(ret.Results) != 1 || !origins.private(ret.Results[0], map[types.Object]bool{}) {
				return ir.NoOwnership
			}
			if !s.info.Types[ret.Results[0]].IsNil() {
				ownership = ir.OwnedResult
			}
		}
	}
	return ownership
}

// grants resolves the results that returns write clauses name.
func (s *source) grants(b *binding) []int {
	var out []int
	for _, name := range b.d.grants {
		i := slices.IndexFunc(b.d.results, func(r param) bool { return r.name == name.text })
		if i < 0 {
			fail(invalid, name.pos, "returns write(%s) expects a result", name.text)
		}
		if !ir.IsPointer(guard.Var(b.sig.Results(), i).Type()) {
			fail(unsupported, name.pos, "returns write(%s) requires a pointer result", name.text)
		}
		out = append(out, i)
	}
	return out
}

// callsOnly reports whether an operand combines calls with values that no
// call changes. Go runs the calls from left to right and leaves the order of
// the other operands open, so a call in such an operand may write.
func (v *valueBuilder) callsOnly(x ast.Expr) bool {
	guard.Depth()
	switch x := ast.Unparen(x).(type) {
	case *ast.BinaryExpr:
		return x.Op != token.LAND && x.Op != token.LOR && v.callsOnly(x.X) && v.callsOnly(x.Y)
	case *ast.UnaryExpr:
		return x.Op != token.AND && v.callsOnly(x.X)
	case *ast.CallExpr:
		name, args := v.callee(x)
		if name == "" {
			return false
		}
		receiver := v.implicitAddress(x)
		for i, arg := range args {
			if _, ok := ast.Unparen(arg).(*ast.Ident); ok && i == 0 && receiver != nil {
				continue // the address of a variable
			}
			if addr, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && addr.Op == token.AND {
				if _, ok := ast.Unparen(addr.X).(*ast.Ident); ok {
					continue
				}
			}
			if !v.unchanging(arg) {
				return false
			}
		}
		return true
	default:
		return v.unchanging(x)
	}
}

// unchanging reports whether an operand reads only constants and variables
// outside the heap.
func (v *valueBuilder) unchanging(x ast.Expr) bool {
	guard.Depth()
	if v.info.Types[x].Value != nil {
		return true
	}
	switch x := ast.Unparen(x).(type) {
	case *ast.Ident:
		return !v.boxed[v.info.Uses[x]] && !containsView(v.info.TypeOf(x))
	case *ast.BinaryExpr:
		return v.unchanging(x.X) && v.unchanging(x.Y)
	case *ast.UnaryExpr:
		return x.Op != token.AND && v.unchanging(x.X)
	case *ast.SelectorExpr:
		return v.info.Selections[x] != nil && !ir.IsPointer(v.info.TypeOf(x.X)) && v.unchanging(x.X)
	}
	return false
}
