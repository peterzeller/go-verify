package property

import (
	"go/ast"
	"go/token"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A definition that owns memory becomes a function that also returns the
// locations it claims. The parameter own is the structure that contains the
// call, or nil.

func field(x ast.Expr, name string) ast.Expr { return &ast.SelectorExpr{X: x, Sel: id(name)} }

func ownParameter() *ast.Field { return param("own", &ast.StarExpr{X: id("gvTrace")}) }

// structure evaluates a call of a definition that owns memory, with the
// locations.
func (a *Adapter) structure(v ir.Value) ast.Expr {
	actuals := structureArgs(v)
	args := make([]ast.Expr, len(actuals))
	for i, arg := range actuals {
		args[i] = a.expression(arg)
	}
	return a.applyStructure(v, args)
}

func structureArgs(v ir.Value) []ir.Value {
	if x, ok := v.Node.(ir.Recursion); ok {
		return x.Args
	}
	return guard.As[ir.Invoke](v.Node).Args
}

// claimStructure prints a permission. Its arguments have to be defined, but it
// is false if memory doesn't have the shape that the definition describes.
func (a *Adapter) claimStructure(v ir.Value, write ast.Expr) ast.Expr {
	var body []ast.Stmt
	var args []ast.Expr
	for i, arg := range structureArgs(v) {
		name := id("gvArgument" + strconv.Itoa(i))
		body = append(body, &ast.AssignStmt{Lhs: []ast.Expr{name}, Tok: token.DEFINE, Rhs: []ast.Expr{a.expression(arg)}})
		args = append(args, name)
	}
	def := guard.As[ir.FunctionOf](guard.As[ir.Invoke](v.Node).Fn.Node).Def
	find := returning(a.structureType(guard.Ptr(def)), a.applyStructure(v, args))
	body = append(body, &ast.ReturnStmt{Results: []ast.Expr{invoke("gvClaimStructure", id(a.trace), write, find)}})
	return call(&ast.FuncLit{Type: signature(id("bool")), Body: &ast.BlockStmt{List: body}})
}

func (a *Adapter) applyStructure(v ir.Value, actuals []ast.Expr) ast.Expr {
	owner := ast.Expr(id("nil"))
	if a.trace == "own" {
		owner = id("own")
	}
	var fn ast.Expr
	var def *ir.Definition
	switch x := v.Node.(type) {
	case ir.Recursion:
		def = guard.Ptr(x.Def)
		fn = invoke(selfName(def))
	case ir.Invoke:
		def = guard.Ptr(guard.As[ir.FunctionOf](x.Fn.Node).Def)
	}
	args := append([]ast.Expr{owner}, actuals...)
	if fn != nil {
		return invoke("gvCallSelf", id("gv"), returning(a.structureType(def), call(fn, args...)))
	}
	return call(a.owner(def), args...)
}

func (a *Adapter) structureType(def *ir.Definition) ast.Expr {
	return index(id("gvStructure"), a.goType(def.Body.Type))
}

// owner prints the function of a definition that owns memory.
func (a *Adapter) owner(def *ir.Definition) ast.Expr {
	// The parameters already refer to one state, and so does everything that
	// the body reads.
	trace, old := a.trace, a.old
	a.trace, a.old = "own", false
	defer func() { a.trace, a.old = trace, old }()
	fields := []*ast.Field{ownParameter()}
	for _, p := range def.Params {
		fields = append(fields, param(bound(p.ID), a.goType(p.Type)))
	}
	body := &ast.FuncLit{Type: signature(a.goType(def.Body.Type), ownParameter()), Body: &ast.BlockStmt{List: a.claims(def.Body)}}
	fn := returning(a.structureType(def), invoke("gvOwns", id("own"), body), fields...)
	if !def.Recursive {
		return fn
	}
	t := signature(a.structureType(def), fields...)
	return invoke("gvRecursive", returning(t, fn, param(selfName(def), signature(t))))
}

func (a *Adapter) claims(v ir.Value) []ast.Stmt {
	guard.Depth()
	bind := func(v ir.BoundVar, x ast.Expr, rest ir.Value) []ast.Stmt {
		name := id(bound(v.ID))
		return append([]ast.Stmt{
			&ast.AssignStmt{Lhs: []ast.Expr{name}, Tok: token.DEFINE, Rhs: []ast.Expr{x}},
			&ast.AssignStmt{Lhs: []ast.Expr{id("_")}, Tok: token.ASSIGN, Rhs: []ast.Expr{name}},
		}, a.claims(rest)...)
	}
	switch x := v.Node.(type) {
	case ir.Own:
		return append([]ast.Stmt{&ast.ExprStmt{X: invoke("gvOwn", id("own"), a.expression(x.X))}}, a.claims(x.Rest)...)
	case ir.Part:
		return bind(x.Var, invoke("gvPart", id("own"), a.structure(x.Of)), x.Rest)
	case ir.Let:
		return bind(x.Var, a.expression(x.Of), x.Rest)
	case ir.Choice:
		branch := &ast.IfStmt{Cond: a.expression(x.Test), Body: &ast.BlockStmt{List: a.claims(x.Yes)}}
		return append([]ast.Stmt{branch}, a.claims(x.No)...)
	}
	return []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{a.expression(v)}}}
}
