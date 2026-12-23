package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Translate parsed contract nodes to Go ASTs in a separate lexical scope.
// Go resolves selectors, operator overloads and untyped constants.
// The logical intrinsics are identified by object identity after checking.
type valueContract struct {
	logic      *logic
	entry      map[string]string
	pkg        *types.Package
	locals     *valueEnv
	intrinsics map[types.Object]string
}

func (l *logic) context() *valueContract {
	c := &valueContract{
		logic: l, pkg: types.NewPackage(l.src.pkg.Path(), "contract"),
		locals: newValueEnv(), intrinsics: map[types.Object]string{},
	}
	add := func(name string, v ir.Value) {
		obj := types.NewVar(0, c.pkg, name, v.Type)
		c.pkg.Scope().Insert(obj)
		c.locals.values[obj] = v
	}
	for name, value := range l.locals {
		add(name, value)
	}
	for name, pkg := range l.binding.spec.imports.packages {
		c.pkg.Scope().Insert(types.NewPkgName(0, c.pkg, name, pkg))
	}
	for name, n := range map[string]int64{"minInt": math.MinInt64, "maxInt": math.MaxInt64} {
		c.pkg.Scope().Insert(types.NewConst(0, c.pkg, name, guard.Predeclared(types.UntypedInt), constant.MakeInt64(n)))
	}
	if l.old {
		entry := map[string]string{}
		c.entry = entry
		for i, p := range l.binding.d.params {
			if _, bound := l.locals[p.name].Node.(ir.Bound); bound {
				continue
			}
			name := "$entry" + p.name
			entry[p.name] = name
			sig := l.binding.sig
			entry := ir.Value{Type: guard.Var(sig.Params(), i).Type(), Node: ir.Input(i)}
			if l.shared[i] {
				entry.Node = ir.Entry(i)
			}
			add(name, entry)
		}
	}
	anyType := guard.Expect[types.TypeName](types.Universe.Lookup("any")).Type()
	arg := func() *types.Var { return types.NewVar(0, c.pkg, "", anyType) }
	intrinsic := func(name string, args ...*types.Var) {
		result := types.NewVar(0, c.pkg, "", guard.Predeclared(types.Bool))
		f := types.NewFunc(0, c.pkg, name, types.NewSignatureType(nil, nil, nil, types.NewTuple(args...), types.NewTuple(result), false))
		c.pkg.Scope().Insert(f)
		c.intrinsics[f] = name
	}
	intrinsic("has", arg())
	intrinsic("sameBits", arg(), arg())
	return c
}

func (c *valueContract) contractAST(x *expr, old bool) ast.Expr {
	guard.Depth()
	if x == nil {
		return nil
	}
	args := x.args
	arg := func(i int) ast.Expr { return c.contractAST(guard.At(args, i), old) }
	switch x.form {
	case nameExpr:
		if old {
			if entry, ok := c.entry[x.text]; ok {
				return ast.NewIdent(entry)
			}
			if obj := c.pkg.Scope().Lookup(x.text); obj != nil {
				_, imported := obj.(*types.PkgName)
				if _, bound := c.locals.values[obj].Node.(ir.Bound); !bound && !imported {
					fail(invalid, x.pos, "%s is unavailable at entry", x.text)
				}
			}
		}
		return ast.NewIdent(x.text)
	case literalExpr:
		return &ast.BasicLit{Kind: x.tok, Value: x.text}
	case unaryExpr:
		if x.tok == token.MUL {
			return &ast.StarExpr{X: arg(0)}
		}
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
		if d := c.logic.binding.spec.decls[x.text]; d != nil && d.pureResult != nil {
			// Let go/types check the surrounding operators and conversions
			// using the declared result type of this application.
			v := c.logic.pureCall(d, x, old)
			name := fmt.Sprintf("$pure%d", len(c.locals.values))
			obj := types.NewVar(0, c.pkg, name, v.Type)
			c.pkg.Scope().Insert(obj)
			c.locals.values[obj] = v
			return ast.NewIdent(name)
		}
		if x.text == "old" {
			if old || c.entry == nil || len(x.args) != 1 {
				fail(invalid, x.pos, "old expects one expression in a write invariant or postcondition")
			}
			return c.contractAST(x.arg(0), true)
		}
		switch x.text {
		case "integer":
			fail(invalid, x.pos, "integer is not a Go value; use it in arithmetic or a comparison")
		case "mathInt":
			fail(invalid, x.pos, "mathInt was replaced by integer, which makes the whole surrounding expression exact")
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
	fail(unsupported, x.pos, "logical quantifier outside a formula")
	return nil
}

func (l *logic) atom(x *expr, want types.Type) ir.Value {
	return l.atomAt(x, want, false)
}

func (l *logic) atomAt(x *expr, want types.Type, old bool) ir.Value {
	c := l.context()
	e := c.contractAST(x, old)
	info := typeInfo()
	if err := c.checkClause(e, &info, want); err != nil {
		fail(invalid, x.pos, "contract expression: %v", err)
	}
	v := expressionBuilder{info: &info, imports: &l.binding.spec.imports, position: func(ast.Node) token.Position { return x.pos }, intrinsics: c.intrinsics}
	return v.expr(e, c.locals)
}

// Type-check a synthetic declaration to use the same machine sizes as
// the package loader. types.CheckExpr alone uses the default int width.
func (c *valueContract) checkClause(e ast.Expr, info *types.Info, want types.Type) error {
	var target ast.Expr
	if want != nil {
		c.pkg.Scope().Insert(types.NewTypeName(0, c.pkg, "$arg", want))
		target = ast.NewIdent("$arg")
	}
	files := token.NewFileSet()
	file := files.AddFile("contract", -1, 2)
	decl := &ast.GenDecl{Tok: token.VAR, TokPos: file.Pos(1), Specs: []ast.Spec{
		&ast.ValueSpec{Type: target, Names: []*ast.Ident{ast.NewIdent("_")}, Values: []ast.Expr{e}},
	}}
	f := &ast.File{Name: ast.NewIdent(c.pkg.Name()), Package: file.Pos(0), FileStart: file.Pos(0), FileEnd: file.Pos(2), Decls: []ast.Decl{decl}}
	cfg := types.Config{Sizes: ir.GoSizes()}
	return types.NewChecker(&cfg, files, c.pkg, info).Files([]*ast.File{f})
}
