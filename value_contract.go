package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Translate parsed contract nodes to Go ASTs in a separate lexical scope.
// Go resolves selectors, operator overloads and untyped constants.
// The logical intrinsics are identified by object identity after checking.
type valueContract struct {
	writable   string
	pkg        *types.Package
	locals     valueEnv
	intrinsics map[types.Object]string
}

func sigPkg(sig *types.Signature) string {
	if sig.Params().Len() > 0 && sig.Params().At(0).Pkg() != nil {
		return sig.Params().At(0).Pkg().Path()
	}
	return "contract"
}

func newValueContract(sig *types.Signature, post bool, write string) *valueContract {
	c := &valueContract{pkg: types.NewPackage(sigPkg(sig), "contract"), locals: valueEnv{}, intrinsics: map[types.Object]string{}}
	for i := 0; i < sig.Params().Len(); i++ {
		p := sig.Params().At(i)
		c.pkg.Scope().Insert(p)
		c.locals[p] = ir.Value{Type: p.Type(), Node: ir.Input(i)}
	}
	if post && write != "" {
		c.writable = write
		obj := c.pkg.Scope().Lookup(write)
		entry := types.NewVar(0, c.pkg, "$entry", obj.Type())
		c.pkg.Scope().Insert(entry)
		c.locals[entry] = c.locals[obj]
		c.locals[obj] = ir.Value{Type: obj.Type(), Node: ir.Select{X: ir.Value{Node: ir.Result{}}, Field: 1}}
	}
	if post && sig.Results().Len() > 0 {
		r := types.NewVar(token.NoPos, c.pkg, "result", sig.Results().At(0).Type())
		c.pkg.Scope().Insert(r)
		c.locals[r] = ir.Value{Type: r.Type(), Node: ir.Result{}}
		if write != "" {
			c.locals[r] = ir.Value{Type: r.Type(), Node: ir.Select{X: ir.Value{Node: ir.Result{}}, Field: 0}}
		}
	}
	for name, n := range map[string]int{"has": 1, "sameBits": 2} {
		args := make([]*types.Var, n)
		for i := range args {
			args[i] = types.NewVar(0, c.pkg, "", types.Universe.Lookup("any").Type())
		}
		result := types.NewVar(0, c.pkg, "", types.Typ[types.Bool])
		f := types.NewFunc(0, c.pkg, name, types.NewSignatureType(nil, nil, nil, types.NewTuple(args...), types.NewTuple(result), false))
		c.pkg.Scope().Insert(f)
		c.intrinsics[f] = name
	}
	return c
}

func (c *valueContract) contractAST(x *expr, old bool) ast.Expr {
	if x == nil {
		return nil
	}
	arg := func(i int) ast.Expr { return c.contractAST(x.args[i], old) }
	switch x.form {
	case nameExpr:
		if old && x.text == c.writable {
			return ast.NewIdent("$entry")
		}
		if old && x.text == "result" {
			fail(invalid, x.pos, "result is unavailable at entry")
		}
		return ast.NewIdent(x.text)
	case literalExpr:
		return &ast.BasicLit{Kind: x.tok, Value: x.text}
	case unaryExpr:
		return &ast.UnaryExpr{Op: x.tok, X: arg(0)}
	case binaryExpr:
		return &ast.BinaryExpr{X: arg(0), Op: x.tok, Y: arg(1)}
	case implicationExpr:
		return &ast.BinaryExpr{X: &ast.UnaryExpr{Op: token.NOT, X: arg(0)}, Op: token.LOR, Y: arg(1)}
	case fieldExpr:
		return &ast.SelectorExpr{X: arg(0), Sel: ast.NewIdent(x.text)}
	case indexExpr:
		return &ast.IndexExpr{X: arg(0), Index: arg(1)}
	case prefixExpr:
		return &ast.SliceExpr{X: arg(0), High: arg(1)}
	case subSliceExpr:
		return &ast.SliceExpr{X: arg(0), Low: arg(1), High: arg(2)}
	case callExpr:
		if x.text == "old" {
			if old || c.writable == "" || len(x.args) != 1 {
				fail(invalid, x.pos, "old expects one expression in a write postcondition")
			}
			return c.contractAST(x.args[0], true)
		}
		call := &ast.CallExpr{Fun: ast.NewIdent(x.text)}
		if x.text == "has" {
			if len(x.args) != 2 {
				fail(invalid, x.pos, "has needs a map and key")
			}
			call.Args = []ast.Expr{&ast.IndexExpr{X: arg(0), Index: arg(1)}}
		} else {
			for _, a := range x.args {
				call.Args = append(call.Args, c.contractAST(a, old))
			}
		}
		return call
	}
	fail(unsupported, x.pos, "quantifiers require the int loop fragment")
	return nil
}

func (c *valueContract) clauses(list []*expr) ir.Value {
	var result ir.Value
	for _, x := range list {
		e := c.contractAST(x, false)
		info := typeInfo()
		if err := c.checkClause(e, &info); err != nil {
			fail(invalid, x.pos, "contract expression: %v", err)
		}
		if basicInfo(info.TypeOf(e))&types.IsBoolean == 0 {
			fail(invalid, x.pos, "expected boolean clause")
		}
		v := valueBuilder{info: &info, position: func(ast.Node) token.Position { return x.pos }, intrinsics: c.intrinsics}
		a := v.expr(e, c.locals)
		if result.Node == nil {
			result = a
		} else {
			result = ir.Value{Type: types.Typ[types.Bool], Node: ir.Binary{Op: token.LAND, X: result, Y: a}}
		}
	}
	if result.Node == nil {
		return boolLiteral(true)
	}
	return result
}

// Type-check a synthetic declaration to use the same machine sizes as
// the package loader. types.CheckExpr alone uses the default int width.
func (c *valueContract) checkClause(e ast.Expr, info *types.Info) error {
	files := token.NewFileSet()
	file := files.AddFile("contract", -1, 2)
	decl := &ast.GenDecl{Tok: token.VAR, TokPos: file.Pos(1), Specs: []ast.Spec{
		&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent("_")}, Values: []ast.Expr{e}},
	}}
	f := &ast.File{Name: ast.NewIdent(c.pkg.Name()), Package: file.Pos(0), FileStart: file.Pos(0), FileEnd: file.Pos(2), Decls: []ast.Decl{decl}}
	cfg := types.Config{Sizes: goSizes()}
	return types.NewChecker(&cfg, files, c.pkg, info).Files([]*ast.File{f})
}
