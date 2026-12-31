package main

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
)

// Go permits only one method of a given name per receiver base type,
// across both value and pointer receivers. Use this key throughout a package.
func (s *source) key(fn *ast.FuncDecl) string {
	if key, ok := s.inits[fn]; ok {
		return key
	}
	if fn.Recv == nil {
		return guard.Ptr(fn.Name).Name
	}
	return functionKey(guard.Expect[types.Func](s.info.Defs[fn.Name]))
}

func functionKey(fn *types.Func) string {
	recv := fn.Signature().Recv()
	if recv == nil {
		return fn.Name()
	}
	base := types.Unalias(recv.Type())
	if ptr, ok := base.(*types.Pointer); ok {
		base = types.Unalias(ptr.Elem())
	}
	return guard.Expect[types.Named](base).Obj().Name() + "." + fn.Name()
}

// Also accept the receiver spelling printed in project reports.
func (s *source) canonical(name string) string {
	if s.functions[name] == nil {
		for key, fn := range s.functions {
			if fn != nil && fn.root().decl.Recv != nil && s.displayName(fn) == s.pkg.Path()+"."+name {
				return key
			}
		}
	}
	return name
}

// Preserve the original Var objects, including the receiver, so that
// shadowing and mutations still use the identities from go/types.
func withReceiver(sig *types.Signature) *types.Signature {
	if sig.Recv() == nil {
		return sig
	}
	params := slices.AppendSeq([]*types.Var{sig.Recv()}, sig.Params().Variables())
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), sig.Results(), false)
}

// Resolve calls by object identity. Method expressions, promoted methods
// and implicit address-taking need additional alias and dispatch rules.
func (v *valueBuilder) callee(c *ast.CallExpr) (string, []ast.Expr) {
	var obj types.Object
	args := c.Args
	if lit := v.literalAt(v.fn, c.Fun); lit != nil {
		return lit.key, args
	}
	if m := v.abstractCall(c); m != nil {
		value := m.value
		if value == nil {
			value = guard.As[*ast.SelectorExpr](ast.Unparen(c.Fun)).X
		}
		return m.name, slices.Concat([]ast.Expr{value}, args)
	}
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		obj = v.info.Uses[f]
	case *ast.SelectorExpr:
		if f == nil {
			return "", nil
		}
		sel := v.info.Selections[f]
		if sel == nil {
			obj = v.info.Uses[f.Sel]
			break
		}
		if len(sel.Index()) != 1 {
			return "", nil
		}
		switch sel.Kind() {
		case types.MethodVal:
			args = slices.Concat([]ast.Expr{f.X}, args)
		case types.MethodExpr:
			// A call of T.M passes the receiver as its first argument.
		default:
			return "", nil
		}
		obj = sel.Obj()
	}
	fn, ok := obj.(*types.Func)
	if !ok || fn == nil {
		return "", nil
	}
	if fn.Pkg() != v.pkg {
		if pkg := v.linkedPackage(fn.Pkg()); pkg != nil {
			if fn.Signature().Recv() != nil {
				v.reject(c, "linked calls require a direct package function")
			}
			key := fn.Name()
			decl := pkg.functions[key]
			if decl == nil || pkg.info.Defs[decl.decl.Name] != fn {
				v.reject(c, "linked calls require a direct package function")
			}
			if v.spec.imports.names[fn] != "" {
				v.reject(c, "ambiguous linked and extern contract")
			}
			if used := pkg.globals(decl); len(used) > 0 {
				v.reject(c, "call of "+fn.FullName()+", which uses the package variable "+used[0].Name()+" of another package")
			}
			name := "linked " + fn.Pkg().Path() + "." + key
			v.targets[name] = target{pkg, key}
			return name, args
		}
		if name := v.spec.imports.names[fn]; name != "" {
			return name, args
		}
		if name := v.library.shipped(v.spec, fn); name != "" {
			return name, args
		}
		if fn.Pkg() != nil {
			v.reject(c, "missing extern func contract for "+fn.Pkg().Path()+"."+fn.Name())
		}
		return "", nil
	}
	// The other calls of an interface method were found above.
	if recv := fn.Signature().Recv(); recv != nil {
		if _, ok := recv.Type().Underlying().(*types.Interface); ok {
			return "", nil
		}
	}
	if f := v.byObject[fn]; f != nil {
		return f.key, args
	}
	return "", nil
}
