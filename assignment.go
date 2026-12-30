package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A destination is a variable or a location in memory. For a location, root
// is a pointer, slice or map. The path then leads to a part of the variable,
// object or element.
type destination struct {
	at     ast.Expr
	object types.Object // nil for memory and for _
	root   *ir.Value
	index  *ir.Value
	path   []step
	view   bool // declares a local array whose elements get locations of their own
}

// A step selects a struct field, or an array element if index is set.
type step struct {
	field int
	index *ir.Value
}

func (d destination) blank() bool { return d.object == nil && d.root == nil }

// target resolves the left side of an assignment. A name on the left of :=
// declares its variable.
func (v *valueBuilder) target(lhs ast.Expr, seq *steps) destination {
	guard.Depth()
	d := destination{at: lhs}
	switch x := ast.Unparen(lhs).(type) {
	case *ast.SelectorExpr:
		path := v.fieldPath(x)
		if v.spec.imports.model(v.info.TypeOf(x.X)) != nil {
			v.reject(lhs, "opaque state can only change through a contracted call")
		}
		// Fields behind the last pointer on the way belong to its object.
		last := lastPointer(v.info.TypeOf(x.X), path)
		if last < 0 {
			d = v.target(x.X, seq)
		} else {
			root := fields(v.expression(x.X, seq), path[:last])
			d.root, path = &root, path[last:]
		}
		for _, field := range path {
			d.path = append(d.path, step{field: field})
		}
	case *ast.StarExpr:
		root := v.expression(x.X, seq)
		d.root = &root
	case *ast.IndexExpr:
		base := v.info.TypeOf(x.X)
		if view, ok := v.view(x.X); ok {
			d.root = &view
		} else if isArray(base) {
			d = v.target(x.X, seq)
		} else {
			root := v.expression(x.X, seq)
			d.root = &root
		}
		index := v.expression(x.Index, seq)
		if _, pointer := arrayPointer(base); pointer || isArray(base) && !v.isView(x.X) {
			d.path = append(d.path, step{index: &index})
		} else {
			d.index = &index
		}
	case *ast.Ident:
		if x.Name == "_" {
			return d
		}
		obj := v.info.ObjectOf(x)
		if v.info.Defs[x] != nil {
			checkDataType(obj.Type(), v.position(x))
			v.declareObject(obj)
		} else if _, ok := v.vars[obj]; !ok {
			v.reject(x, "expected local destination")
		} else if v.boxed[obj] {
			root := v.varValue(v.vars[obj])
			d.root = &root
			return d
		}
		d.object = obj
	default:
		v.reject(lhs, "unsupported assignment target")
	}
	d.at = lhs
	return d
}

func (v *valueBuilder) isView(x ast.Expr) bool {
	_, ok := v.view(x)
	return ok
}

// lastPointer finds the last field of a path that is selected through a
// pointer, or -1.
func lastPointer(t types.Type, path []int) int {
	last := -1
	for i, field := range path {
		if ptr, ok := guard.Underlying(t).(*types.Pointer); ok {
			last, t = i, ptr.Elem()
		}
		t = guard.Field(t, field).Type()
	}
	return last
}

// whole reads the variable, object or element that contains the target.
func (v *valueBuilder) whole(d destination) ir.Value {
	if d.root == nil {
		return v.varValue(v.vars[d.object])
	}
	root := *d.root
	if d.index == nil {
		elem := guard.Expect[types.Pointer](guard.Underlying(root.Type)).Elem()
		return ir.Value{Type: elem, Node: ir.Deref{Root: root}}
	}
	read := ir.Access{X: root, Index: *d.index}
	switch t := guard.Underlying(root.Type).(type) {
	case *types.Slice:
		return ir.Value{Type: t.Elem(), Node: read}
	case *types.Map:
		return ir.Value{Type: t.Elem(), Node: read}
	}
	v.reject(d.at, "expected a slice or map element")
	return ir.Value{}
}

func partAt(x ir.Value, path []step) ir.Value {
	for _, s := range path {
		if s.index == nil {
			x = project(x, s.field, guard.Field(x.Type, s.field).Type())
		} else {
			elem := guard.Expect[types.Array](guard.Underlying(x.Type)).Elem()
			x = ir.Value{Type: elem, Node: ir.Access{X: x, Index: *s.index}}
		}
	}
	return x
}

// store writes a value to the target.
func (v *valueBuilder) store(d destination, rhs ir.Value) ir.Cmd {
	if d.blank() {
		// The value is computed, since an invalid access panics.
		return ir.Bind{ID: v.fresh(), RHS: rhs, Next: ir.Skip{}}
	}
	if obj := d.object; obj != nil {
		if id, ok := rhs.Node.(ir.Local); ok && len(d.path) == 0 && v.program.LocalNames[id] == "" {
			v.program.LocalNames[id] = obj.Name()
		}
		x := v.vars[obj]
		if v.boxed[obj] {
			return v.newCell(d.at, obj, rhs)
		}
		if v.views[obj] && !d.view {
			v.reject(d.at, "copying a local array that is also sliced")
		}
		return ir.Assign{Var: x, Value: replacePart(v.whole(d), d.path, rhs)}
	}
	if d.index != nil {
		return ir.Store{Root: *d.root, Index: d.index, Value: replacePart(v.whole(d), d.path, rhs)}
	}
	object := v.whole(d)
	st, record := guard.Underlying(object.Type).(*types.Struct)
	if !record {
		return ir.Store{Root: *d.root, Value: replacePart(object, d.path, rhs)}
	}
	if len(d.path) > 0 {
		field := d.path[0].field
		current := project(object, field, st.Field(field).Type())
		return ir.Store{Root: *d.root, Field: field, Value: replacePart(current, d.path[1:], rhs)}
	}
	if st.NumFields() == 0 {
		v.reject(d.at, "store of a zero-size value")
	}
	// A struct spans one location per field. Compute the whole value first.
	id := v.fresh()
	var stores []ir.Cmd
	for i := range st.NumFields() {
		value := project(ir.Value{Type: object.Type, Node: id}, i, st.Field(i).Type())
		stores = append(stores, ir.Store{Root: *d.root, Field: i, Value: value})
	}
	return ir.Bind{ID: id, RHS: rhs, Next: block(stores)}
}

func replacePart(orig ir.Value, path []step, rhs ir.Value) ir.Value {
	guard.Depth()
	if len(path) == 0 {
		return ir.Value{Type: orig.Type, Node: rhs.Node}
	}
	part := replacePart(partAt(orig, path[:1]), path[1:], rhs)
	if index := path[0].index; index != nil {
		return ir.Value{Type: orig.Type, Node: ir.With{X: orig, Index: *index, Elem: part}}
	}
	st := guard.Expect[types.Struct](guard.Underlying(orig.Type))
	fields := make([]ir.Value, st.NumFields())
	for i := range fields {
		fields[i] = project(orig, i, st.Field(i).Type())
	}
	field := path[0].field
	if field < 0 || field >= len(fields) {
		guard.Reject("invalid field %d", field)
	}
	fields[field] = part
	return ir.Value{Type: orig.Type, Node: ir.Record{Fields: fields}}
}

var compound = map[token.Token]token.Token{
	token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
	token.SHL_ASSIGN: token.SHL, token.SHR_ASSIGN: token.SHR,
}

// update translates x op= y. The operands of x are evaluated once.
func (v *valueBuilder) update(lhs ast.Expr, tok token.Token, rhs func(*steps) ir.Value) ir.Cmd {
	var seq steps
	d := v.fix(v.target(lhs, &seq), &seq)
	if d.blank() {
		v.reject(lhs, "expected an assignment target")
	}
	old := partAt(v.whole(d), d.path)
	op, ok := compound[tok]
	if !ok || basicInfo(old.Type)&types.IsInteger == 0 {
		v.reject(lhs, "unsupported compound assignment")
	}
	value := ir.Value{Type: old.Type, Node: ir.Binary{Op: op, X: old, Y: rhs(&seq)}}
	return seq.then(v.store(d, value))
}

// save binds a value now, so that later commands can't change it.
func (v *valueBuilder) save(x ir.Value, seq *steps) ir.Value {
	switch x.Node.(type) {
	case ir.Local, ir.Input, ir.Const, ir.Zero:
		return x
	}
	id := v.fresh()
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Bind{ID: id, RHS: x, Next: rest} })
	return ir.Value{Type: x.Type, Node: id}
}

// fix saves the operands of a target.
func (v *valueBuilder) fix(d destination, seq *steps) destination {
	for _, operand := range []**ir.Value{&d.root, &d.index} {
		if *operand != nil {
			saved := v.save(**operand, seq)
			*operand = &saved
		}
	}
	d.path = slices.Clone(d.path)
	for i := range d.path {
		if index := d.path[i].index; index != nil {
			saved := v.save(*index, seq)
			d.path[i].index = &saved
		}
	}
	return d
}

// assign translates =, := and var with one or more targets. Go first
// evaluates the operands of the targets and the values, and then stores
// from left to right.
func (v *valueBuilder) assign(lhs, rhs []ast.Expr) ir.Cmd {
	if len(lhs) == len(rhs) {
		// A variable that only names a function literal has no value.
		silent := func(x ast.Expr) bool { return v.silent(x) }
		for i := slices.IndexFunc(lhs, silent); i >= 0; i = slices.IndexFunc(lhs, silent) {
			lhs, rhs = slices.Concat(lhs[:i], lhs[i+1:]), slices.Concat(rhs[:i], rhs[i+1:])
		}
		if len(lhs) == 0 {
			return ir.Skip{}
		}
	}
	var operands []ast.Expr
	for _, x := range lhs {
		operands = append(operands, v.targetOperands(x)...)
	}
	v.checkOrder(slices.Concat(operands, rhs)...)
	var seq steps
	// A value on the right of := still refers to a shadowed variable, but it
	// is a different object, so the targets can be declared first.
	targets := make([]destination, len(lhs))
	for i, x := range lhs {
		targets[i] = v.target(x, &seq)
		if len(lhs) > 1 {
			targets[i] = v.fix(targets[i], &seq)
		}
	}
	wants := make([]types.Type, len(lhs))
	for i, d := range targets {
		if !d.blank() {
			wants[i] = v.info.TypeOf(lhs[i])
		}
	}
	values := make([]ir.Value, len(lhs))
	switch len(rhs) {
	case 0:
		for i, d := range targets {
			values[i] = zero(guard.Ptr(guard.As[*types.Var](d.object)).Type())
		}
	case len(lhs):
		for i, x := range rhs {
			if lit := v.viewLiteral(lhs[i], x); lit != nil {
				t := types.NewSlice(guard.Expect[types.Array](guard.Underlying(wants[i])).Elem())
				values[i], targets[i].view = v.sliceLiteral(lit, t, &seq), true
				continue
			}
			values[i] = v.operand(x, wants[i], &seq)
			if len(lhs) > 1 {
				values[i] = v.save(values[i], &seq)
			}
		}
	case 1:
		value := v.expression(rhs[0], &seq)
		if tuple, ok := value.Type.(*types.Tuple); ok && tuple.Len() == len(lhs) {
			for i := range values {
				values[i] = component(value, i)
			}
		} else if len(lhs) == 2 {
			var ok ir.Value
			value, ok = v.commaOK(rhs[0], value, &seq)
			values[0], values[1] = v.save(value, &seq), v.save(ok, &seq)
		} else {
			v.reject(rhs[0], "expected a multi-result call")
		}
		for i := range values {
			values[i] = v.convert(rhs[0], values[i], wants[i])
		}
	default:
		v.reject(rhs[0], "assignment count mismatch")
	}
	cmds := make([]ir.Cmd, len(lhs))
	for i, d := range targets {
		cmds[i] = v.store(d, values[i])
	}
	return seq.then(block(cmds))
}

// viewLiteral returns the literal that initializes a new local array that the
// function also slices.
func (v *valueBuilder) viewLiteral(lhs, rhs ast.Expr) *ast.CompositeLit {
	id, ok := ast.Unparen(lhs).(*ast.Ident)
	if !ok || v.info.Defs[id] == nil || !v.views[v.info.Defs[id]] {
		return nil
	}
	lit, _ := ast.Unparen(rhs).(*ast.CompositeLit)
	return lit
}

// commaOK gives the two results of a map lookup or type assertion.
func (v *valueBuilder) commaOK(at ast.Expr, x ir.Value, seq *steps) (value, ok ir.Value) {
	switch read := x.Node.(type) {
	case ir.Access:
		if _, ok := guard.Underlying(read.X.Type).(*types.Map); ok {
			read.Presence = true
			return x, boolNode(read)
		}
	case ir.Unbox:
		read.X = v.save(read.X, seq)
		test := boolNode(ir.HasType{Tag: read.Tag, X: read.X})
		// A failed assertion gives the zero value and doesn't panic.
		return ir.Value{Type: x.Type, Node: ir.UnboxOr{Tag: read.Tag, X: read.X}}, test
	}
	v.reject(at, "expected a multi-result call, map lookup or type assertion")
	return x, ok
}

func (v *valueBuilder) returnValues(x *ast.ReturnStmt) ir.Cmd {
	results := v.program.Signature.Results()
	v.checkOrder(x.Results...)
	var seq steps
	var values []ir.Value
	switch {
	case len(x.Results) == 0:
		for obj := range results.Variables() {
			value, ok := v.variable(obj)
			if !ok {
				value = zero(obj.Type()) // named _
			}
			values = append(values, value)
		}
	case len(x.Results) == 1 && results.Len() > 1:
		tuple := v.expression(x.Results[0], &seq)
		same := true
		for i := range results.Len() {
			value, want := component(tuple, i), guard.Var(results, i).Type()
			same = same && ir.IsInterface(value.Type) == ir.IsInterface(want)
			values = append(values, v.convert(x.Results[0], value, want))
		}
		if !same {
			tuple = ir.Value{Type: results, Node: ir.Record{Fields: values}}
		}
		stores := v.assignResults(x, values, &seq)
		return seq.then(block(append(stores, ir.Return{Result: tuple})))
	default:
		for i, e := range x.Results {
			values = append(values, v.operand(e, guard.Var(results, i).Type(), &seq))
		}
	}
	stores := v.assignResults(x, values, &seq)
	result := ir.Value{Type: results, Node: ir.Record{Fields: values}}
	if len(values) == 1 {
		result = values[0]
	}
	return seq.then(block(append(stores, ir.Return{Result: result})))
}

// assignResults sets the named results to the operands of a return. Only a
// result in a heap object can be read afterwards, through a pointer to it. All
// operands are computed before the first store.
func (v *valueBuilder) assignResults(x *ast.ReturnStmt, values []ir.Value, seq *steps) []ir.Cmd {
	boxed := map[int]ir.Var{}
	for i := range values {
		if obj := guard.Var(v.concrete.Results(), i); v.boxed[obj] {
			boxed[i] = v.vars[obj]
		}
	}
	if len(x.Results) == 0 || len(boxed) == 0 {
		return nil
	}
	var stores []ir.Cmd
	for i := range values {
		values[i] = v.save(values[i], seq)
		if cell, ok := boxed[i]; ok {
			root := v.varValue(cell)
			stores = append(stores, v.store(destination{at: x.Results[0], root: &root}, values[i]))
		}
	}
	return stores
}

// importedSentinel is an error variable of another package, such as io.EOF.
// It returns nil for any other selector.
func (v *valueBuilder) importedSentinel(sel *ast.SelectorExpr) *ir.ErrorValue {
	obj, ok := v.info.Uses[sel.Sel].(*types.Var)
	if !ok || obj.IsField() || obj.Pkg() == v.pkg || !ir.IsError(obj.Type()) {
		return nil
	}
	pkg := guard.Ptr(obj.Pkg())
	name := pkg.Name() + "." + obj.Name()
	for alias, imported := range v.spec.imports.packages {
		if guard.Ptr(imported).Path() == pkg.Path() {
			name = alias + "." + obj.Name()
		}
	}
	if _, assumed := v.d.assumes[name]; !assumed {
		v.reject(sel, fmt.Sprintf("package error sentinel requires import %q and assumes %s in the contract file", pkg.Path(), name))
	}
	v.program.AddSentinel(name)
	return &ir.ErrorValue{Package: pkg.Path(), Name: obj.Name()}
}

// errorResult evaluates an operand of type error. No method is called when Go
// boxes a named integer. Never treat a mutable global as a constant.
func (v *valueBuilder) errorResult(e ast.Expr, seq *steps) ir.Value {
	e = ast.Unparen(e)
	typ := types.Universe.Lookup("error").Type()
	if v.info.Types[e].IsNil() {
		return zero(typ)
	}
	if id, ok := e.(*ast.Ident); ok {
		obj, ok := v.info.Uses[id].(*types.Var)
		if ok && obj.Parent() == v.pkg.Scope() && ir.IsError(obj.Type()) {
			if _, assumed := v.d.assumes[obj.Name()]; !assumed {
				v.reject(id, "package error sentinel requires assumes "+obj.Name())
			}
			v.program.AddSentinel(obj.Name())
			return ir.Value{Type: typ, Node: v.errorTag(obj.Name(), nil)}
		}
	}
	if sel, ok := e.(*ast.SelectorExpr); ok {
		if tag := v.importedSentinel(sel); tag != nil {
			return ir.Value{Type: typ, Node: *tag}
		}
	}
	x := v.expression(e, seq)
	if ir.IsError(x.Type) {
		return x
	}
	named, ok := types.Unalias(x.Type).(*types.Named)
	if !ok || named.Obj().Parent() != v.pkg.Scope() || named.TypeArgs().Len() != 0 || basicInfo(x.Type)&types.IsInteger == 0 {
		v.reject(e, "error result requires nil, a named package integer or a declared sentinel")
	}
	return ir.Value{Type: typ, Node: v.errorTag(named.Obj().Name(), &x)}
}
