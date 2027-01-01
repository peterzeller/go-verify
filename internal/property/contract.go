// Package property emits a Go test adapter for an already checked contract.
// Native Go operators in the target-width worker implement machine arithmetic.
package property

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type Clause struct {
	Position token.Position
	Text     string
	Pre      bool
	Value    ir.Value
}

type Adapter struct {
	Package      *types.Package
	Contract     *ir.Contract
	Clauses      []Clause
	Skipped      []int
	Implications []string
	skip         bool // the current clause has a part that can't be executed
	now          string
	old          bool
	trace        string // the variable that collects claims
	imports      []*types.PkgName
}

func id(name string) *ast.Ident { return ast.NewIdent(name) }

func lit(s string) ast.Expr                         { return &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote(s)} }
func num(n int) ast.Expr                            { return &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(n)} }
func call(fn ast.Expr, args ...ast.Expr) ast.Expr   { return &ast.CallExpr{Fun: fn, Args: args} }
func invoke(name string, args ...ast.Expr) ast.Expr { return call(id(name), args...) }
func index(a ast.Expr, i ast.Expr) ast.Expr         { return &ast.IndexExpr{X: a, Index: i} }
func (a *Adapter) typed(name string, t types.Type) ast.Expr {
	return a.assertValue(id(name), t)
}

func (a *Adapter) assertValue(value ast.Expr, t types.Type) ast.Expr {
	// A type assertion on a nil error would panic.
	if ir.IsError(t) {
		return invoke("gvError", value)
	}
	if ir.IsDynamic(t) {
		return call(index(id("gvNilable"), a.goType(t)), value)
	}
	return &ast.TypeAssertExpr{X: value, Type: a.goType(t)}
}
func param(name string, t ast.Expr) *ast.Field {
	return &ast.Field{Names: []*ast.Ident{id(name)}, Type: t}
}
func signature(result ast.Expr, args ...*ast.Field) *ast.FuncType {
	ft := &ast.FuncType{Params: &ast.FieldList{List: args}}
	if result != nil {
		ft.Results = &ast.FieldList{List: []*ast.Field{{Type: result}}}
	}
	return ft
}
func predicate(body ast.Expr, args ...*ast.Field) ast.Expr {
	return returning(id("bool"), body, args...)
}
func returning(result, body ast.Expr, args ...*ast.Field) *ast.FuncLit {
	return &ast.FuncLit{Type: signature(result, args...), Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{body}}}}}
}

func (a *Adapter) goType(t types.Type) ast.Expr {
	guard.Depth()
	if logical := a.logicalType(t); logical != nil {
		return logical
	}
	switch u := types.Unalias(t).(type) {
	case *types.Basic:
		if u.Kind() == types.UnsafePointer {
			return &ast.SelectorExpr{X: id(a.qualifier(types.Unsafe)), Sel: id("Pointer")}
		}
		return id(u.Name())
	case *types.Named:
		obj := u.Obj()
		pkg := obj.Pkg()
		if pkg == nil || pkg == a.Package {
			return id(obj.Name())
		}
		return &ast.SelectorExpr{X: id(a.qualifier(pkg)), Sel: id(obj.Name())}
	case *types.Struct:
		fields := &ast.FieldList{}
		for f := range u.Fields() {
			field := &ast.Field{Type: a.goType(f.Type())}
			if !f.Embedded() {
				field.Names = []*ast.Ident{id(f.Name())}
			}
			fields.List = append(fields.List, field)
		}
		return &ast.StructType{Fields: fields}
	case *types.Pointer:
		return &ast.StarExpr{X: a.goType(u.Elem())}
	case *types.Slice:
		return &ast.ArrayType{Elt: a.goType(u.Elem())}
	case *types.Map:
		return &ast.MapType{Key: a.goType(u.Key()), Value: a.goType(u.Elem())}
	case *types.Array:
		return &ast.ArrayType{Len: num(int(u.Len())), Elt: a.goType(u.Elem())}
	case *types.Interface, *types.Signature, *types.Chan:
		text := types.TypeString(u, func(pkg *types.Package) string {
			if pkg == a.Package {
				return ""
			}
			return a.qualifier(pkg)
		})
		if x, err := parser.ParseExpr(text); err == nil {
			return &ast.ParenExpr{X: x}
		}
	}
	panic(guard.Problem(fmt.Sprintf("unexpected contract type %v", t)))
}

// Imports are file-scoped. The generated test has its own aliases,
// independent of both the Go source and the contract file.
func (a *Adapter) qualifier(pkg *types.Package) string {
	if pkg.Path() == "testing" {
		return "testing"
	}
	for _, imp := range a.imports {
		if imp != nil && imp.Imported() == pkg {
			return imp.Name()
		}
	}
	name := fmt.Sprintf("gvImported%d", len(a.imports))
	// At most one clash for each name in the package scope.
	scope := a.Package.Scope()
	for range scope.Len() {
		if scope.Lookup(name) == nil {
			break
		}
		name += "_"
	}
	a.imports = append(a.imports, types.NewPkgName(token.NoPos, a.Package, name, pkg))
	return name
}

func literal(t types.Type, c constant.Value) ast.Expr {
	if c == nil {
		guard.Reject("missing property test literal")
	}
	switch c.Kind() {
	case constant.Bool:
		return id(c.ExactString())
	case constant.String:
		return lit(constant.StringVal(c))
	case constant.Complex:
		return invoke("complex", number(t, constant.Real(c)), number(t, constant.Imag(c)))
	default:
		return number(t, c)
	}
}

func number(t types.Type, c constant.Value) ast.Expr {
	if c == nil {
		guard.Reject("missing numeric literal")
	}
	negative := constant.Sign(c) < 0
	if negative {
		c = constant.UnaryOp(token.SUB, c, 0)
	}
	if c == nil {
		guard.Reject("invalid numeric literal")
	}
	lit := &ast.BasicLit{Kind: token.INT, Value: c.ExactString()}
	if c.Kind() == constant.Float {
		f, _ := constant.Float64Val(c)
		if k := guard.Basic(t).Kind(); k == types.Float32 || k == types.Complex64 {
			single, _ := constant.Float32Val(c)
			f = float64(single)
		}
		lit = &ast.BasicLit{Kind: token.FLOAT, Value: strconv.FormatFloat(f, 'x', -1, 64)}
	}
	if negative {
		return &ast.UnaryExpr{Op: token.SUB, X: lit}
	}
	return lit
}

func (a *Adapter) expression(v ir.Value) ast.Expr {
	guard.Depth()
	e := a.expression
	g := id("gv")
	switch x := v.Node.(type) {
	case ir.Input:
		return a.assertValue(index(id(a.world()), num(int(x))), v.Type)
	case ir.Result:
		a.skipOldReference(v.Type)
		return a.typed("out", v.Type)
	case ir.Old:
		return a.entryValue(x.X)
	case ir.Choice:
		ret := func(v ir.Value) ast.Stmt { return &ast.ReturnStmt{Results: []ast.Expr{e(v)}} }
		branch := &ast.IfStmt{Cond: e(x.Test), Body: &ast.BlockStmt{List: []ast.Stmt{ret(x.Yes)}}}
		return call(&ast.FuncLit{Type: signature(a.goType(v.Type)), Body: &ast.BlockStmt{List: []ast.Stmt{branch, ret(x.No)}}})
	case ir.Box:
		if references(x.X.Type) && !ir.IsPointer(x.X.Type) {
			// Its references may belong to the separate entry state.
			a.skip = true
		}
		return call(a.goType(v.Type), e(x.X))
	case ir.SameElement:
		slot := func(s, i ir.Value) ast.Expr { return &ast.UnaryExpr{Op: token.AND, X: index(e(s), e(i))} }
		return invoke("gvSamePointer", slot(x.A, x.I), slot(x.B, x.J))
	case ir.ErrorValue:
		// Errors of a linked package keep its path and can't be named here.
		if x.Package != a.Package.Path() {
			a.skip = true
			return id("nil")
		}
		if x.Payload == nil {
			return id(x.Name)
		}
		return call(id("error"), e(*x.Payload))
	case ir.Bound:
		a.skipOldReference(v.Type)
		return id(fmt.Sprintf("q%d", x))
	case ir.Const:
		return call(a.goType(v.Type), literal(v.Type, x.V))
	case ir.Zero:
		if ir.IsInductive(v.Type) {
			a.skip = true
		}
		return &ast.StarExpr{X: invoke("new", a.goType(v.Type))}
	case ir.Unary:
		return &ast.UnaryExpr{Op: x.Op, X: e(x.X)}
	case ir.Binary:
		left, right := e(x.X), e(x.Y)
		if x.Implication.IsValid() {
			a.Implications = append(a.Implications, x.Implication.String())
			left = invoke("gvAntecedent", g, num(len(a.Implications)-1), left)
		}
		if x.Op.Precedence() == token.EQL.Precedence() {
			// Evaluate each operand exactly once, including nested comparisons.
			if ir.IsInductive(x.X.Type) {
				same := id("gvDataEqual")
				if x.Op == token.EQL {
					return invoke("gvCompare", g, left, lit(x.Op.String()), right, same)
				}
				other := predicate(&ast.UnaryExpr{Op: token.NOT, X: call(same, id("a"), id("b"))}, param("a", a.goType(x.X.Type)), param("b", a.goType(x.Y.Type)))
				return invoke("gvCompare", g, left, lit(x.Op.String()), right, other)
			}
			compare := predicate(&ast.BinaryExpr{X: id("a"), Op: x.Op, Y: id("b")}, param("a", a.goType(x.X.Type)), param("b", a.goType(x.Y.Type)))
			return invoke("gvCompare", g, left, lit(x.Op.String()), right, compare)
		}
		return &ast.BinaryExpr{X: left, Op: x.Op, Y: right}
	case ir.Select:
		if _, tuple := x.X.Type.(*types.Tuple); tuple {
			values := &ast.TypeAssertExpr{X: id("out"), Type: &ast.ArrayType{Elt: id("any")}}
			return a.assertValue(index(values, num(x.Field)), v.Type)
		}
		field := guard.Field(x.X.Type, x.Field)
		return &ast.SelectorExpr{X: e(x.X), Sel: id(field.Name())}
	case ir.Deref:
		return &ast.StarExpr{X: e(x.Root)}
	case ir.Access:
		if x.Presence {
			return invoke("gvHas", e(x.X), e(x.Index))
		}
		if ir.IsInteger(x.Index.Type) {
			return index(e(x.X), invoke("gvPosition", e(x.Index), invoke("len", e(x.X))))
		}
		return index(e(x.X), e(x.Index))
	case ir.Permission:
		return a.permission(x)
	case ir.Reslice:
		z := &ast.SliceExpr{X: e(x.X), Low: e(x.Low)}
		if x.High != nil {
			z.High = e(*x.High)
		}
		if x.Max != nil {
			z.Max, z.Slice3 = e(*x.Max), true
		}
		return z
	case ir.ApplyBuiltin:
		args := make([]ast.Expr, len(x.Args))
		for i, op := range x.Args {
			args[i] = e(op)
		}
		switch x.Op {
		case ir.SameValue:
			return invoke("gvSameValue", args...)
		case ir.SamePointer:
			if ir.IsHandle(x.Args[0].Type) {
				return invoke("gvSameValue", args...)
			}
			return invoke("gvSamePointer", args...)
		case ir.IsNil:
			return &ast.BinaryExpr{X: guard.At(args, 0), Op: token.EQL, Y: id("nil")}
		case ir.Convert:
			if ir.IsInteger(guard.At(x.Args, 0).Type) {
				return call(a.goType(v.Type), invoke("gvWrap", args...))
			}
			return call(a.goType(v.Type), args...)
		case ir.ByteString:
			return call(a.goType(v.Type), args...)
		}
		name := map[ir.Builtin]string{ir.LengthOf: "len", ir.CapacityOf: "cap", ir.Maximum: "max", ir.RealPart: "real", ir.ImagPart: "imag", ir.ComplexOf: "complex", ir.Minimum: "min", ir.SameSlice: "gvSameSlice", ir.FloatBits: "gvFloat64bits"}[x.Op]
		if x.Op == ir.FloatBits && guard.Basic(x.Args[0].Type).Kind() == types.Float32 {
			name = "gvFloat32bits"
		}
		return invoke(name, args...)
	case ir.ToNatural:
		return invoke("gvNatural", e(x.X))
	case ir.Mathematical:
		return invoke("gvBig", e(x.X))
	case ir.Number:
		n := x.N
		if n == nil {
			guard.Reject("missing mathematical literal")
		}
		return invoke("gvBig", lit(n.ExactString()))
	case ir.MathBinary:
		name := "gvMath"
		if x.Op.Precedence() == token.EQL.Precedence() {
			return invoke("gvRelation", g, e(x.X), lit(x.Op.String()), e(x.Y))
		}
		return invoke(name, e(x.X), lit(x.Op.String()), e(x.Y))
	default:
		if out := a.contents(v); out != nil {
			return out
		}
	}
	panic(guard.Problem(fmt.Sprintf("unexpected contract node %T", v.Node)))
}

// permission claims the locations of a reference. The worker checks that
// claims of one state don't overlap and that nothing else changes.
func (a *Adapter) permission(p ir.Permission) ast.Expr {
	write := id(strconv.FormatBool(p.Write))
	if ir.OwnedCall(p.X) {
		return a.claimStructure(p.X, write)
	}
	x := a.expression(p.X)
	args := []ast.Expr{id(a.trace), write, x}
	bound := func(v *ir.Value, limit string) ast.Expr {
		b := a.expression(*v)
		if ir.IsInteger(v.Type) {
			return invoke("gvPosition", b, invoke(limit, x))
		}
		return b
	}
	switch p.X.Type.Underlying().(type) {
	case *types.Pointer:
		field := -1
		if p.Field != nil {
			field = *p.Field
		}
		return invoke("gvClaimObject", append(args, num(field))...)
	case *types.Map:
		return invoke("gvClaimMap", args...)
	}
	if p.Element != nil {
		return invoke("gvClaimElement", append(args, bound(p.Element, "len"))...)
	}
	view := &ast.SliceExpr{X: x}
	if p.Low != nil {
		view.Low = bound(p.Low, "cap")
	}
	if p.High != nil {
		view.High = bound(p.High, "cap")
	}
	args[2] = view
	return invoke("gvClaimSlice", args...)
}

func (a *Adapter) Test(name string) *ast.FuncDecl {
	a.Skipped = nil
	a.Implications = nil
	a.imports = nil
	params := a.Contract.Signature.Params()
	names := &ast.CompositeLit{Type: &ast.ArrayType{Elt: id("string")}}
	for i := 0; i < params.Len(); i++ {
		names.Elts = append(names.Elts, lit(params.At(i).Name()))
	}
	checks := &ast.CompositeLit{Type: &ast.ArrayType{Elt: id("gvClause")}}
	for i, c := range a.Clauses {
		a.skip, a.old, a.trace = false, false, "gv"
		a.now = "final"
		if c.Pre {
			a.now = "inputs"
		}
		implications, imports := a.Implications, a.imports
		body := a.expression(c.Value)
		if a.skip {
			a.Skipped = append(a.Skipped, i)
			a.Implications, a.imports = implications, imports
			continue
		}
		check := predicate(body, param("gv", &ast.StarExpr{X: id("gvTrace")}), param("inputs", &ast.ArrayType{Elt: id("any")}), param("final", &ast.ArrayType{Elt: id("any")}), param("out", id("any")))
		checks.Elts = append(checks.Elts, &ast.CompositeLit{Elts: []ast.Expr{num(i), id(strconv.FormatBool(c.Pre)), check}})
	}
	written := &ast.CompositeLit{Type: &ast.ArrayType{Elt: id("int")}}
	for i := range params.Len() {
		if a.Contract.WritesInput(i) {
			written.Elts = append(written.Elts, num(i))
		}
	}
	var target ast.Expr = id(name)
	if method := a.Contract.Method; method != nil {
		target = &ast.SelectorExpr{X: &ast.ParenExpr{X: a.goType(guard.Var(params, 0).Type())}, Sel: id(method.Name())}
	}
	run := invoke("gvRun", target, names, written, checks)
	return &ast.FuncDecl{Name: id("TestGoVerifyProperties"), Type: signature(nil, param("_", &ast.StarExpr{X: &ast.SelectorExpr{X: id("testing"), Sel: id("T")}})), Body: &ast.BlockStmt{List: append(a.fieldAccessors(), &ast.ExprStmt{X: run})}}
}

// Generate typed address accessors only for private fields of local records.
// The embedded worker cannot set those fields through reflection alone.
func (a *Adapter) fieldAccessors() []ast.Stmt {
	var stmts []ast.Stmt
	seen := map[types.Type]bool{}
	var visit func(types.Type)
	visit = func(t types.Type) {
		guard.Depth()
		t = types.Unalias(t)
		if seen[t] {
			return
		}
		seen[t] = true
		switch u := guard.Underlying(t).(type) {
		case *types.Pointer:
			visit(u.Elem())
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type())
				if f.Name() == "_" || f.Exported() || f.Pkg() != a.Package {
					continue
				}
				addr := &ast.UnaryExpr{Op: token.AND, X: &ast.SelectorExpr{X: id("p"), Sel: id(f.Name())}}
				get := &ast.FuncLit{
					Type: signature(id("any"), param("p", &ast.StarExpr{X: a.goType(t)})),
					Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{addr}}}},
				}
				stmts = append(stmts, &ast.ExprStmt{X: invoke("gvRegisterField", lit(f.Name()), get)})
			}
		}
	}
	for p := range a.Contract.Signature.Params().Variables() {
		visit(p.Type())
	}
	return stmts
}
