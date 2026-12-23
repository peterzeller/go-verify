// Package property emits a Go test adapter for an already checked contract.
// Native Go operators in the target-width worker implement machine arithmetic.
package property

import (
	"fmt"
	"go/ast"
	"go/constant"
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
	higher       bool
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
	// Error results only participate in nil tests. A nil interface stored
	// as any is already nil and a type assertion on it would panic.
	if ir.IsError(t) {
		return value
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
	switch u := types.Unalias(t).(type) {
	case *types.Basic:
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
		for i := 0; i < u.NumFields(); i++ {
			fields.List = append(fields.List, param(u.Field(i).Name(), a.goType(u.Field(i).Type())))
		}
		return &ast.StructType{Fields: fields}
	case *types.Pointer:
		return &ast.StarExpr{X: a.goType(u.Elem())}
	case *types.Slice:
		return &ast.ArrayType{Elt: a.goType(u.Elem())}
	case *types.Map:
		return &ast.MapType{Key: a.goType(u.Key()), Value: a.goType(u.Elem())}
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
		return &ast.TypeAssertExpr{X: index(id("inputs"), num(int(x))), Type: a.goType(v.Type)}
	case ir.Entry:
		return e(ir.Value{Type: v.Type, Node: ir.Input(x)})
	case ir.Exit:
		// The parameter is not written and the worker creates no aliases,
		// so its entry snapshot has the same contents.
		return e(ir.Value{Type: v.Type, Node: ir.Input(x)})
	case ir.Result:
		return a.typed("out", v.Type)
	case ir.PureCall:
		params := make([]*ast.Field, len(x.Args))
		args := make([]ast.Expr, len(x.Args))
		for i, arg := range x.Args {
			params[i] = param(fmt.Sprintf("q%d", x.Params[i]), a.goType(arg.Type))
			args[i] = e(arg)
		}
		return call(returning(a.goType(v.Type), e(x.Body), params...), args...)
	case ir.Choice:
		ret := func(v ir.Value) ast.Stmt { return &ast.ReturnStmt{Results: []ast.Expr{e(v)}} }
		branch := &ast.IfStmt{Cond: e(x.Test), Body: &ast.BlockStmt{List: []ast.Stmt{ret(x.Yes)}}}
		return call(&ast.FuncLit{Type: signature(a.goType(v.Type)), Body: &ast.BlockStmt{List: []ast.Stmt{branch, ret(x.No)}}})
	case ir.SameSlot:
		slot := func(s, i ir.Value) ast.Expr { return &ast.UnaryExpr{Op: token.AND, X: index(e(s), e(i))} }
		return &ast.BinaryExpr{X: slot(x.A, x.I), Op: token.EQL, Y: slot(x.B, x.J)}
	case ir.ErrorMatch:
		var expected ast.Expr = id(x.Expected.Name)
		if x.Expected.Payload != nil {
			expected = call(expected, e(*x.Expected.Payload))
		}
		return &ast.BinaryExpr{X: e(x.Err), Op: token.EQL, Y: expected}
	case ir.Bound:
		return id(fmt.Sprintf("q%d", x))
	case ir.Const:
		return call(a.goType(v.Type), literal(v.Type, x.V))
	case ir.Zero:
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
			compare := predicate(&ast.BinaryExpr{X: id("a"), Op: x.Op, Y: id("b")}, param("a", a.goType(x.X.Type)), param("b", a.goType(x.Y.Type)))
			return invoke("gvCompare", g, left, lit(x.Op.String()), right, compare)
		}
		return &ast.BinaryExpr{X: left, Op: x.Op, Y: right}
	case ir.Select:
		if _, tuple := x.X.Type.(*types.Tuple); tuple {
			values := &ast.TypeAssertExpr{X: id("out"), Type: &ast.ArrayType{Elt: id("any")}}
			return a.assertValue(index(values, num(x.Field)), v.Type)
		}
		if _, ok := x.X.Node.(ir.Result); ok && a.Contract.Writable() {
			if x.Field == 0 {
				return a.typed("out", v.Type)
			}
			return a.typed("final", v.Type)
		}
		field := guard.Field(x.X.Type, x.Field)
		return &ast.SelectorExpr{X: e(x.X), Sel: id(field.Name())}
	case ir.Deref:
		return &ast.StarExpr{X: e(x.Root)}
	case ir.Access:
		if x.Presence {
			return invoke("gvHas", e(x.X), e(x.Index))
		}
		return index(e(x.X), e(x.Index))
	case ir.RegionCheck:
		view := ir.Value{Type: x.View.X.Type, Node: x.View}
		return invoke("gvRegion", g, e(view), id(strconv.FormatBool(x.Write)))
	case ir.Reslice:
		z := &ast.SliceExpr{X: e(x.X), Low: e(x.Low)}
		if x.High != nil {
			z.High = e(*x.High)
		}
		return z
	case ir.ApplyBuiltin:
		args := make([]ast.Expr, len(x.Args))
		for i, op := range x.Args {
			args[i] = e(op)
		}
		switch x.Op {
		case ir.SamePointer:
			return &ast.BinaryExpr{X: guard.At(args, 0), Op: token.EQL, Y: guard.At(args, 1)}
		case ir.IsNil:
			return &ast.BinaryExpr{X: guard.At(args, 0), Op: token.EQL, Y: id("nil")}
		case ir.Convert, ir.ByteString:
			return call(a.goType(v.Type), args...)
		}
		name := map[ir.Builtin]string{ir.LengthOf: "len", ir.CapacityOf: "cap", ir.Maximum: "max", ir.RealPart: "real", ir.ImagPart: "imag", ir.ComplexOf: "complex", ir.SameBits: "gvSameBits"}[x.Op]
		return invoke(name, args...)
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
	case ir.Quantifier:
		sl := e(x.Slice)
		var n ast.Expr = invoke("len", sl)
		if x.Count != nil {
			n = e(*x.Count)
		}
		bound := fmt.Sprintf("q%d", x.Binder)
		idx, elem := "_", bound
		if x.Indices {
			idx, elem = bound, "_"
		}
		body := predicate(e(x.Body), param(idx, id("int")), param(elem, a.goType(guard.Expect[types.Slice](guard.Underlying(x.Slice.Type)).Elem())))
		return invoke("gvQuant", g, lit(x.Pos.String()), lit(x.Name), id(strconv.FormatBool(x.All)), id(strconv.FormatBool(x.Indices)), sl, invoke("gvCount", n), body)
	case ir.ForallPred:
		// Never weaken a partially executable formula by substituting true.
		// The entire enclosing clause is omitted and marked incomplete.
		a.higher = true
		return id("false")
	}
	panic(guard.Problem(fmt.Sprintf("unexpected contract node %T", v.Node)))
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
		a.higher = false
		implications, imports := a.Implications, a.imports
		body := a.expression(c.Value)
		if a.higher {
			a.Skipped = append(a.Skipped, i)
			a.Implications, a.imports = implications, imports
			continue
		}
		check := predicate(body, param("gv", &ast.StarExpr{X: id("gvTrace")}), param("inputs", &ast.ArrayType{Elt: id("any")}), param("final", id("any")), param("out", id("any")))
		checks.Elts = append(checks.Elts, &ast.CompositeLit{Elts: []ast.Expr{num(i), id(strconv.FormatBool(c.Pre)), check}})
	}
	visible := false
	for _, access := range a.Contract.Borrows {
		if access.Write && access.View == nil {
			visible = true
		}
	}
	write := &ast.CompositeLit{Type: id("gvWrite"), Elts: []ast.Expr{num(a.Contract.WriteParam()), id(strconv.FormatBool(visible))}}
	var target ast.Expr = id(name)
	if method := a.Contract.Method; method != nil {
		target = &ast.SelectorExpr{X: &ast.ParenExpr{X: a.goType(guard.Var(params, 0).Type())}, Sel: id(method.Name())}
	}
	run := invoke("gvRun", target, names, write, checks)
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
		case *types.Map:
			visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type())
				if f.Exported() || f.Pkg() != a.Package {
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
