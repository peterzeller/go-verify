package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A valueBuilder translates a function body. Each Go variable becomes a
// variable of the program, and each statement one command.
type valueBuilder struct {
	*translation
	*expressionBuilder
	vars   map[types.Object]ir.Var // the cell of a variable that is boxed
	names  map[string]bool         // of the program's variables
	boxed  map[types.Object]bool   // variables that live in a heap object
	views  map[types.Object]bool   // local arrays that the body slices
	nils   map[ast.Expr]types.Type // the type that each nil operand takes
	next   ir.Local
	chosen map[string]bool // the uses clauses that a direct call needed
	loops  int             // that enclose the current statement

	deferred []deferral // the calls that a return has to run, see deferCall
	joins    bool       // in a branch that the statements after its if can follow
	jumps    map[*ast.BranchStmt]jump
	frames   []*frame // the loops and switches around the current statement

	// See mutexes.go.
	shared  []ir.Mutex          // the mutexes that others can use
	created map[ir.Local]bool   // the objects that this function creates once
	origins map[ir.Var]ir.Value // what a variable holds that never changes
	changed map[types.Object]bool

	group    *taskGroup // see waitgroups.go
	starting bool       // the arguments are those of a go statement
}

// Both contracts and executable code contain Go expressions. Only an
// expression in a function body can use variables or call helpers.
type expressionBuilder struct {
	body     *valueBuilder
	held     map[types.Object]ir.Value // placeholders of a contract expression
	info     *types.Info
	position func(ast.Node) token.Position
	src      *source
	frozen   func(ir.Value) ir.Value // see the function frozen
}

func boolLiteral(b bool) ir.Value {
	return ir.Value{Type: guard.Predeclared(types.Bool), Node: ir.Const{V: constant.MakeBool(b)}}
}
func zero(t types.Type) ir.Value { return ir.Value{Type: t, Node: ir.Zero{}} }
func (v *expressionBuilder) reject(n ast.Node, msg string) {
	fail(unsupported, v.position(n), "%s", msg)
}

func (v *valueBuilder) declared(name *ast.Ident) *types.Var {
	return guard.Expect[types.Var](v.info.Defs[name])
}

// fieldPath lists the fields that a selector passes. A promoted field is
// reached through the embedded ones.
func (v *expressionBuilder) fieldPath(field *ast.SelectorExpr) []int {
	sel := v.info.Selections[field]
	if sel == nil || sel.Kind() != types.FieldVal {
		v.reject(field, "expected a struct field")
	}
	return sel.Index()
}

// fields selects fields one after another and follows each pointer on the way.
func fields(x ir.Value, path []int) ir.Value {
	for _, i := range path {
		x = pointed(x)
		x = project(x, i, guard.Field(x.Type, i).Type())
	}
	return x
}

// pointed is the target of a pointer, and any other value itself.
func pointed(x ir.Value) ir.Value {
	if ptr, ok := guard.Underlying(x.Type).(*types.Pointer); ok {
		return ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: x}}
	}
	return x
}

// operand evaluates an expression that Go assigns to a type.
func (v *expressionBuilder) operand(e ast.Expr, want types.Type, seq *steps) ir.Value {
	if ir.IsError(want) && v.body != nil {
		return v.body.errorResult(e, seq)
	}
	return v.convert(e, v.expression(e, seq), want)
}

// convert is Go's implicit conversion to the type of an assignment target.
// It only changes the representation of a value that becomes an interface.
func (v *expressionBuilder) convert(at ast.Node, x ir.Value, want types.Type) ir.Value {
	if want == nil || x.Type == nil {
		return x
	}
	from, to := ir.IsInterface(x.Type), ir.IsInterface(want)
	switch {
	case from && to:
		return ir.Value{Type: want, Node: x.Node}
	case ir.IsError(x.Type) != ir.IsError(want):
		v.reject(at, "conversion between error and "+ir.TypeString(map[bool]types.Type{true: want, false: x.Type}[ir.IsError(x.Type)]))
	case to:
		tag, ok := typeTag(x.Type)
		if !ok {
			v.reject(at, "conversion of type "+x.Type.String()+" to an interface")
		}
		return ir.Value{Type: want, Node: ir.Box{Tag: tag, X: x}}
	}
	return x
}

// view reads a local array that the body slices. Its elements live in memory,
// so the program holds a slice of them.
func (v *expressionBuilder) view(e ast.Expr) (ir.Value, bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || v.body == nil || !v.body.views[v.info.ObjectOf(id)] {
		return ir.Value{}, false
	}
	return v.body.variable(v.info.ObjectOf(id))
}

func (v *expressionBuilder) expr(e ast.Expr) ir.Value { return v.expression(e, nil) }

func (v *expressionBuilder) expression(e ast.Expr, seq *steps) ir.Value {
	guard.Depth()
	e = ast.Unparen(e)
	body := v.body
	if body != nil {
		if body.spec.imports.model(v.info.TypeOf(e)) != nil {
			v.reject(e, "opaque pointers permit only nil tests and direct calls")
		}
	}
	tv := v.info.Types[e]
	if tv.Type == nil || tv.IsType() {
		v.reject(e, "expected a typed value")
	}
	if body != nil {
		if t := body.nils[e]; t != nil {
			return zero(t)
		}
	}
	if body != nil {
		if f, ok := body.functionNamed(e, tv.Type); ok {
			return f
		}
	}
	// A helper's complete result tuple is validated at its signature.
	if call, ok := e.(*ast.CallExpr); ok && body != nil {
		if name, actuals := body.callee(call); name != "" {
			return body.call(call, name, actuals, seq)
		}
	}
	t := types.Default(tv.Type)
	if tuple, ok := t.(*types.Tuple); ok {
		// A comma-ok lookup also carries the presence bit. The assignment
		// translator extracts it from the same access.
		switch e.(type) {
		case *ast.IndexExpr, *ast.TypeAssertExpr:
		default:
			v.reject(e, "expected a multi-result call, map lookup or type assertion")
		}
		t = tuple.At(0).Type()
	}
	checkDataType(t, v.position(e))
	if tv.Value != nil {
		if reason := v.src.platformExpression(e, v.info); reason != "" {
			v.reject(e, "constant "+reason+" may differ between platforms")
		}
		name := ""
		if x, ok := ast.Unparen(e).(*ast.Ident); ok && basicInfo(t)&types.IsString != 0 {
			// A local constant can have the same name as one of the package.
			if c := v.info.Uses[x]; c != nil && c.Pkg() != nil && c.Parent() == c.Pkg().Scope() && c.Pkg().Path() == v.src.pkg.Path() {
				name = x.Name
			}
		}
		return ir.Value{Type: t, Node: ir.Const{V: tv.Value, Name: name}}
	}
	sub := func(x ast.Expr) ir.Value { return v.expression(x, seq) }
	var node ir.ValueNode
	switch x := e.(type) {
	case *ast.Ident:
		obj := v.info.ObjectOf(x)
		if val, ok := v.held[obj]; ok {
			return val
		}
		if body != nil {
			if body.views[obj] {
				v.reject(x, "copying a local array that is also sliced")
			}
			if val, ok := body.variable(obj); ok {
				return val
			}
		}
		v.reject(x, "expected a parameter or local variable")
	case *ast.UnaryExpr:
		switch x.Op {
		case token.SUB, token.NOT, token.XOR, token.ADD:
			node = ir.Unary{Op: x.Op, X: sub(x.X)}
		case token.AND:
			if body == nil {
				v.reject(x, "address in a contract")
			}
			if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
				return body.allocate(x, sub(lit), seq)
			}
			return body.address(x.X)
		}
	case *ast.StarExpr:
		node = ir.Deref{Root: sub(x.X)}
	case *ast.BinaryExpr:
		nilX, nilY := v.info.Types[x.X].IsNil(), v.info.Types[x.Y].IsNil()
		if nilX || nilY {
			a := x.X
			if nilX {
				a = x.Y
			}
			var ptr ir.Value
			if body != nil && body.spec.imports.model(v.info.TypeOf(a)) != nil {
				ptr = body.opaqueInput(a)
			} else {
				ptr = sub(a)
			}
			node = ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{ptr}}
			if x.Op == token.NEQ {
				node = ir.Unary{Op: token.NOT, X: ir.Value{Type: t, Node: node}}
			}
			break
		}
		if body != nil && (x.Op == token.LAND || x.Op == token.LOR) && body.needsSteps(x.Y) {
			if seq == nil {
				v.reject(x.Y, "call or allocation in a conditionally evaluated operand")
			}
			return body.shortCircuit(x, seq)
		}
		a := sub(x.X)
		// Never hoist a call out of the right side of a short circuit.
		var b ir.Value
		if x.Op == token.LAND || x.Op == token.LOR {
			b = v.expr(x.Y)
		} else {
			b = sub(x.Y)
		}
		node = v.operation(x, x.Op, a, b, t)
	case *ast.IndexExpr:
		base, view := v.view(x.X)
		if !view {
			base = sub(x.X)
			if isArray(pointed(base).Type) {
				base = pointed(base)
			}
		}
		node = ir.Access{X: base, Index: sub(x.Index)}
	case *ast.TypeAssertExpr:
		if x.Type == nil || body == nil {
			v.reject(x, "type switch")
		}
		return v.assertion(x, sub(x.X), t)
	case *ast.SliceExpr:
		r := ir.Reslice{Low: zero(guard.Predeclared(types.Int))}
		if _, array := v.info.TypeOf(x.X).Underlying().(*types.Array); array {
			view, ok := v.view(x.X)
			if !ok {
				v.reject(x, "array slicing requires a local array whose address isn't taken and that no function literal uses")
			}
			r.X = view
		} else {
			r.X = sub(x.X)
			if isArray(pointed(r.X).Type) {
				v.reject(x, "array slicing requires a local array whose address isn't taken and that no function literal uses")
			}
		}
		if x.Low != nil {
			r.Low = sub(x.Low)
		}
		if x.High != nil {
			hi := sub(x.High)
			r.High = &hi
		}
		if x.Slice3 {
			limit := sub(x.Max)
			r.Max = &limit
		}
		node = r
	case *ast.SelectorExpr:
		if body != nil {
			if tag := body.importedSentinel(x); tag != nil {
				node = *tag
				break
			}
		}
		path := v.fieldPath(x)
		node = v.frozen(fields(sub(guard.Ptr(x).X), path)).Node
	case *ast.FuncLit:
		if body == nil {
			v.reject(x, "Go function literal in a contract")
		}
		return body.functionValue(x, body.literals[x], t)
	case *ast.CompositeLit:
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			// []*T{{...}} stands for []*T{&T{...}}.
			if body == nil {
				v.reject(x, "allocation in a contract")
			}
			return body.allocate(x, v.composite(x, ptr.Elem(), seq), seq)
		}
		return v.composite(x, t, seq)
	case *ast.CallExpr:
		if v.info.Types[x.Fun].IsType() && len(x.Args) == 1 && (ir.IsInterface(t) || ir.IsError(t)) {
			return v.operand(x.Args[0], t, seq)
		}
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if _, builtin := builtinCall(v.info, x); builtin == "" && !v.info.Types[x.Fun].IsType() && body != nil {
			body.rejectCall(x)
		}
		var obj types.Object
		if ok {
			obj = v.info.ObjectOf(id)
		} else if !v.info.Types[x.Fun].IsType() {
			v.reject(x, "expected a builtin or conversion")
		}
		if _, name := builtinCall(v.info, x); name == "copy" || body != nil && body.source.textBytes(x) {
			if body == nil {
				v.reject(x, "statement in a contract")
			}
			if name == "copy" {
				return body.copyElements(x, seq)
			}
			return body.bytesOf(x, seq)
		}
		if b, ok := obj.(*types.Builtin); ok && (b.Name() == "make" || b.Name() == "append") {
			if body == nil {
				v.reject(x, "allocation in a contract")
			}
			return body.newStorage(x, b.Name(), seq)
		}
		if b, ok := obj.(*types.Builtin); ok && b.Name() == "new" && body != nil {
			return body.allocate(x, zero(guard.Expect[types.Pointer](guard.Underlying(t)).Elem()), seq)
		}
		if len(x.Args) == 1 && body != nil && body.nils[ast.Unparen(x.Args[0])] != nil {
			return zero(t) // []int(nil)
		}
		args := make([]ir.Value, 0, len(x.Args))
		for _, arg := range x.Args {
			args = appendArgument(args, sub(arg))
		}
		if v.info.Types[x.Fun].IsType() {
			if len(args) == 1 && basicInfo(t)&types.IsString != 0 {
				if sl, ok := args[0].Type.Underlying().(*types.Slice); ok && types.Identical(sl.Elem(), guard.Predeclared(types.Uint8)) {
					node = ir.ApplyBuiltin{Op: ir.ByteString, Args: args}
					break
				}
			}
			if len(args) == 1 && !ir.IsPointer(t) && types.IdenticalIgnoreTags(t.Underlying(), args[0].Type.Underlying()) {
				return ir.Value{Type: t, Node: ir.ApplyBuiltin{Op: ir.Convert, Args: args}}
			}
			if len(args) != 1 || basicInfo(t)&types.IsInteger == 0 || basicInfo(args[0].Type)&types.IsInteger == 0 {
				v.reject(x, "expected an integer conversion or byte slice to string")
			}
			node = ir.ApplyBuiltin{Op: ir.Convert, Args: args}
		} else if _, ok := obj.(*types.Builtin); ok {
			op, known := map[string]ir.Builtin{"len": ir.LengthOf, "cap": ir.CapacityOf, "real": ir.RealPart, "imag": ir.ImagPart, "complex": ir.ComplexOf}[id.Name]
			if extremum, ok := map[string]ir.Builtin{"max": ir.Maximum, "min": ir.Minimum}[id.Name]; ok && len(args) == 2 && basicInfo(t)&types.IsInteger != 0 {
				node = ir.ApplyBuiltin{Op: extremum, Args: args}
			} else if known && !isArray(args[0].Type) {
				node = ir.ApplyBuiltin{Op: op, Args: args}
			}
		}
	}
	if node == nil {
		v.reject(e, fmt.Sprintf("unsupported value expression %T", e))
	}
	return ir.Value{Type: t, Node: node}
}

// composite translates a literal of a struct, array, slice or map type.
func (v *expressionBuilder) composite(x *ast.CompositeLit, t types.Type, seq *steps) ir.Value {
	if a, ok := guard.Underlying(t).(*types.Array); ok {
		return v.arrayLiteral(x, t, a, seq)
	}
	st, ok := guard.Underlying(t).(*types.Struct)
	if !ok {
		switch {
		case v.body == nil:
			v.reject(x, "allocation in a contract")
		case seq == nil:
			v.reject(x, "allocation in a conditionally evaluated operand")
		case isMap(t):
			return v.body.mapLiteral(x, t, seq)
		}
		return v.body.sliceLiteral(x, t, seq)
	}
	fields := make([]ir.Value, st.NumFields())
	for i := range fields {
		fields[i] = zero(st.Field(i).Type())
	}
	for i, item := range x.Elts {
		if kv, ok := item.(*ast.KeyValueExpr); ok {
			k := guard.Expect[ast.Ident](kv.Key)
			_, path, _ := types.LookupFieldOrMethod(t, false, guard.Field(t, 0).Pkg(), k.Name)
			if len(path) != 1 {
				v.reject(k, "expected direct field")
			}
			i = path[0]
			item = kv.Value
		}
		if i < 0 || i >= len(fields) {
			v.reject(item, "invalid field in struct literal")
		}
		fields[i] = v.operand(item, st.Field(i).Type(), seq)
	}
	return ir.Value{Type: t, Node: ir.Record{Fields: fields}}
}

// arrayLiteral stores the elements into a zero array. An index is a constant.
func (v *expressionBuilder) arrayLiteral(x *ast.CompositeLit, t types.Type, a *types.Array, seq *steps) ir.Value {
	out := zero(t)
	v.indexed(x, func(i int64, item ast.Expr) {
		index := ir.Value{Type: intType(), Node: ir.Const{V: constant.MakeInt64(i)}}
		out = ir.Value{Type: t, Node: ir.With{X: out, Index: index, Elem: v.operand(item, a.Elem(), seq)}}
	})
	return out
}

// indexed calls do for each element of an array or slice literal.
func (v *expressionBuilder) indexed(x *ast.CompositeLit, do func(int64, ast.Expr)) {
	next := int64(0)
	for _, item := range x.Elts {
		if kv, ok := item.(*ast.KeyValueExpr); ok {
			key := v.info.Types[kv.Key].Value
			if key == nil {
				v.reject(kv, "expected a constant array index")
			}
			n, ok := constant.Int64Val(constant.ToInt(key))
			if !ok {
				v.reject(kv, "expected a constant array index")
			}
			next, item = n, kv.Value
		}
		do(next, item)
		next++
	}
}

// operation applies a binary operator to two values.
func (v *expressionBuilder) operation(at ast.Node, op token.Token, a, b ir.Value, t types.Type) ir.ValueNode {
	if ir.IsError(a.Type) || ir.IsError(b.Type) {
		// Two errors of one type that has no equality would panic. A sentinel
		// is assumed to be comparable.
		if !sentinel(a) && !sentinel(b) {
			v.reject(at, "error comparisons require nil or a declared sentinel on one side")
		}
		return ir.Binary{Op: op, X: a, Y: b}
	}
	if (op == token.SHL || op == token.SHR) && basicInfo(b.Type)&types.IsInteger == 0 {
		v.reject(at, "shift count must be an integer")
	}
	if !scalar(a.Type) {
		if ptr, ok := guard.Underlying(a.Type).(*types.Pointer); ok && zeroSize(ptr.Elem()) {
			v.reject(at, "comparison of pointers to zero-size variables")
		}
		if ir.IsInterface(a.Type) || ir.IsInterface(b.Type) {
			v.reject(at, "interface comparisons require nil")
		}
		if !hasEquality(a.Type) {
			v.reject(at, "expected comparable value data")
		}
	}
	if ir.IsPointer(a.Type) || ir.IsHandle(a.Type) {
		var node ir.ValueNode = ir.ApplyBuiltin{Op: ir.SamePointer, Args: []ir.Value{a, b}}
		if op == token.NEQ {
			node = ir.Unary{Op: token.NOT, X: ir.Value{Type: t, Node: node}}
		}
		return node
	}
	if basicInfo(a.Type)&types.IsComplex != 0 && op != token.EQL && op != token.NEQ && op != token.ADD && op != token.SUB {
		v.reject(at, "unsupported complex operation")
	}
	return ir.Binary{Op: op, X: a, Y: b}
}

// assertion translates x.(T) for a type T that is no interface. An assertion
// to an interface depends on methods, which a value doesn't record.
func (v *expressionBuilder) assertion(at *ast.TypeAssertExpr, x ir.Value, t types.Type) ir.Value {
	if ir.IsError(x.Type) || ir.IsError(t) || ir.IsInterface(t) {
		v.reject(at, "type assertion between interfaces or on an error")
	}
	tag, ok := typeTag(t)
	if !ok {
		v.reject(at, "type assertion to "+t.String())
	}
	return ir.Value{Type: t, Node: ir.Unbox{Tag: tag, X: x}}
}

func sentinel(x ir.Value) bool {
	e, ok := x.Node.(ir.ErrorValue)
	return ok && e.Payload == nil
}
