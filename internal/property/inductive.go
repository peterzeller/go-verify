package property

import (
	"go/ast"
	"go/token"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// inductive emits the parts of contracts that use a declared type, whose
// values are of type *gvData.
func (a *Adapter) inductive(v ir.Value) ast.Expr {
	switch x := v.Node.(type) {
	case ir.Construct:
		in, _ := ir.InductiveOf(v.Type)
		args := []ast.Expr{lit(ir.TypeString(v.Type)), lit(guard.At(in.Constructors, x.Constructor).Name), num(x.Constructor)}
		for _, arg := range x.Args {
			// The type of a constant would get lost.
			args = append(args, call(&ast.ParenExpr{X: a.goType(arg.Type)}, a.expression(arg)))
		}
		return invoke("gvConstruct", args...)
	case ir.BuiltBy:
		return &ast.BinaryExpr{X: field(a.expression(x.X), "tag"), Op: token.EQL, Y: num(x.Constructor)}
	case ir.Component:
		a.skipOldReference(v.Type)
		in, _ := ir.InductiveOf(x.X.Type)
		args := []ast.Expr{a.expression(x.X), lit(x.Name)}
		for _, c := range in.Constructors {
			args = append(args, num(c.Index(x.Name)))
		}
		return a.assertValue(invoke("gvComponent", args...), v.Type)
	case ir.Match:
		body := []ast.Stmt{&ast.AssignStmt{Lhs: []ast.Expr{id("gvWhole")}, Tok: token.DEFINE, Rhs: []ast.Expr{a.expression(x.X)}}}
		cases := &ast.BlockStmt{}
		for i, c := range x.Cases {
			var list []ast.Stmt
			for j, p := range c.Vars {
				name := id(bound(p.ID))
				list = append(list,
					&ast.AssignStmt{Lhs: []ast.Expr{name}, Tok: token.DEFINE, Rhs: []ast.Expr{a.assertValue(index(field(id("gvWhole"), "fields"), num(j)), p.Type)}},
					&ast.AssignStmt{Lhs: []ast.Expr{id("_")}, Tok: token.ASSIGN, Rhs: []ast.Expr{name}})
			}
			list = append(list, &ast.ReturnStmt{Results: []ast.Expr{a.expression(c.Body)}})
			cases.List = append(cases.List, &ast.CaseClause{List: []ast.Expr{num(i)}, Body: list})
		}
		body = append(body, &ast.SwitchStmt{Tag: field(id("gvWhole"), "tag"), Body: cases},
			&ast.ExprStmt{X: invoke("panic", call(id("gvProblem"), lit("unknown constructor")))})
		return call(&ast.FuncLit{Type: signature(a.goType(v.Type)), Body: &ast.BlockStmt{List: body}})
	}
	return nil
}
