package runtimecheck

import (
	"fmt"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

func symbol(obj *types.Func) string {
	if obj == nil || obj.Pkg() == nil {
		return ""
	}
	name := obj.Name()
	if sig, ok := obj.Type().(*types.Signature); ok && sig.Recv() != nil {
		t := sig.Recv().Type()
		if ptr, ok := t.(*types.Pointer); ok {
			t = ptr.Elem()
		}
		if n, ok := t.(*types.Named); ok {
			name = n.Obj().Name() + "." + name
		}
	}
	return obj.Pkg().Path() + "." + name
}

func imported(c *ssa.CallCommon) string {
	if c.IsInvoke() {
		return symbol(c.Method)
	}
	if fn := c.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok {
			return symbol(obj)
		}
		if fn.Pkg != nil && fn.Name() == "init" {
			return fn.Pkg.Pkg.Path() + ".init"
		}
	}
	return ""
}

func isImported(c *ssa.CallCommon, path, name string) bool {
	return imported(c) == path+"."+name
}

func (f *function) call(ins ssa.CallInstruction) {
	c := ins.Common()
	if b, ok := c.Value.(*ssa.Builtin); ok {
		f.builtin(ins, b.Name())
		return
	}
	if fn := c.StaticCallee(); fn != nil {
		if target := f.localFn(fn); target != nil {
			args := c.Args
			if closure, ok := c.Value.(*ssa.MakeClosure); ok && fn != target && target.Signature.Recv() != nil {
				args = append(slices.Clone(closure.Bindings), args...)
			}
			f.activate(target, args)
			f.outputs(ins, target, false)
			return
		}
		if fn.Pkg != nil && (f.local[fn.Pkg.Pkg] || f.localPath(fn.Pkg.Pkg.Path())) {
			f.err(ins, "local call without a linked body")
			return
		}
		if obj, ok := fn.Object().(*types.Func); ok && obj.Pkg() != nil && f.localPath(obj.Pkg().Path()) {
			f.err(ins, "local method without a linked body")
			return
		}
		f.foreign(ins)
		return
	}
	f.check(ir.Invoke, c.Value, "nil function or interface")
	if c.IsInvoke() {
		for _, fn := range f.order {
			if fn.Signature.Recv() != nil && fn.Name() == c.Method.Name() && types.Identical(fn.Signature, c.Signature()) {
				// An interface value may contain a typed nil. Unknown
				// receivers cannot satisfy a non-nil requirement by boxing.
				f.activate(fn, nil)
			}
		}
		if !f.local[c.Method.Pkg()] {
			f.foreign(ins)
		}
		return
	}
	if fn, ok := c.Value.(*ssa.Call); ok && f.localFn(fn.Call.StaticCallee()) == nil && imported(&fn.Call) != "" {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(imported(&fn.Call) + " result")})
		for _, v := range c.Args {
			f.callback(v)
		}
		return
	}
	targets := 0
	for _, target := range f.order {
		if types.Identical(target.Signature, c.Signature()) {
			if target.Signature.Recv() == nil {
				f.activate(target, c.Args)
			} else {
				f.activate(target, nil)
			}
			targets++
		}
	}
	if targets == 0 {
		f.err(ins, "unresolved function value "+c.Value.Name())
	}
}

func (f *function) activate(target *ssa.Function, args []ssa.Value) {
	f.site(ir.Site{Effect: ir.Activate, Key: f.entries[target], Detail: "recursive call to " + target.String()})
	f.propagate(target)
	for i, v := range target.Params {
		if nullable(v.Type()) {
			actual := zero
			if i < len(args) {
				actual = f.observe(args[i])
			}
			f.publish(slot{argument, target, i}, actual, "parameter of "+target.String())
		}
	}
}

func (f *function) closure(c *ssa.MakeClosure) {
	fn, ok := c.Fn.(*ssa.Function)
	if !ok {
		f.err(c, "unknown closure")
		return
	}
	if target := f.localFn(fn); target == fn {
		for i, v := range c.Bindings {
			if nullable(v.Type()) {
				f.publish(slot{capture, fn, i}, f.observe(v), "closure capture")
			}
		}
	} else if target != nil && target.Signature.Recv() != nil {
		if len(c.Bindings) != 1 {
			f.err(c, "unknown bound receiver")
			return
		}
		f.publish(slot{argument, target, 0}, f.observe(c.Bindings[0]), "bound receiver")
	}
}

func (f *function) callback(v ssa.Value) {
	if _, ok := v.Type().Underlying().(*types.Signature); !ok {
		return
	}
	switch x := v.(type) {
	case *ssa.MakeClosure:
		if fn, ok := x.Fn.(*ssa.Function); ok {
			if target := f.localFn(fn); target != nil {
				f.activate(target, nil)
			}
		}
	case *ssa.Function:
		if target := f.localFn(x); target != nil {
			f.activate(target, nil)
		}
	default:
		if !isNil(v) {
			for _, fn := range f.order {
				if types.Identical(fn.Signature, v.Type().Underlying()) {
					f.activate(fn, nil)
				}
			}
		}
	}
}

func (f *function) builtin(ins ssa.CallInstruction, name string) {
	c := ins.Common()
	switch name {
	case "len", "cap", "min", "max", "real", "imag", "complex", "recover", "clear", "copy", "append", "print", "println":
	case "delete":
		f.key(guard.At(c.Args, 1))
	default:
		f.err(ins, "unmodeled builtin "+name)
	}
}

func (f *function) foreign(ins ssa.CallInstruction) {
	name := imported(ins.Common())
	if name == "" {
		f.err(ins, "unresolved imported call")
		return
	}
	for _, v := range ins.Common().Args {
		f.callback(v)
	}
	f.site(ir.Site{Effect: ir.Foreign, Key: f.external(name)})
	f.outputs(ins, nil, true)
}

func (f *function) outputs(ins ssa.CallInstruction, target *ssa.Function, external bool) {
	c, ok := ins.(*ssa.Call)
	if !ok {
		return
	}
	out := func(v ssa.Value, index int) {
		if external {
			f.libraryValue(v, imported(&c.Call), index)
		} else if nullable(v.Type()) {
			f.origin(v, slot{result, target, index})
		}
	}
	if _, tuple := c.Type().(*types.Tuple); tuple {
		if refs := c.Referrers(); refs != nil {
			for _, r := range *refs {
				if e, ok := r.(*ssa.Extract); ok && e.Tuple == c {
					out(e, e.Index)
				}
			}
		}
	} else {
		out(c, 0)
	}
}

func (f *function) libraryValue(v ssa.Value, name string, index int) {
	if index != 0 {
		return
	}
	r := f.observe(v)
	switch name {
	case "go/types.Struct.NumFields", "go/types.Tuple.Len", "reflect.Value.Len", "reflect.Value.Cap",
		"reflect.Value.NumField", "go/types.Signature.TypeParams.Len", "go/types.Basic.Kind":
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.AtMost, X: zero, Y: r})
	case "go/ast.Preorder", "maps.Keys", "slices.Backward", "slices.Chunk", "go/types.Tuple.Variables",
		"go/types.Struct.Fields", "sync.OnceValue", "go/token.NewFileSet", "go/token.FileSet.AddFile",
		"go/types.NewPackage", "go/types.NewSignatureType", "go/types.NewVar", "go/types.NewStruct",
		"go/types.NewPointer", "go/types.NewField", "go/types.Type.Underlying", "go/types.Object.Type",
		"go/types.Tuple.At", "go/types.Struct.Field", "go/types.Pointer.Elem", "go/types.Slice.Elem",
		"go/types.Map.Key", "go/types.Map.Elem", "go/types.Package.Scope", "go/types.Selection.Obj",
		"go/types.Named.Obj", "go/types.Func.Type", "go/types.Var.Type", "go/types.TypeName.Type",
		"go/types.Unalias", "os/exec.Command", "os/exec.CommandContext", "flag.NewFlagSet",
		"flag.FlagSet.String", "math/rand.New", "math/rand.NewSource", "github.com/gofrs/flock.New",
		"reflect.Value.Type", "reflect.TypeFor", "reflect.Type.Elem", "reflect.Type.Key", "reflect.Type.In",
		"golang.org/x/tools/go/ssa.Value.Type", "golang.org/x/tools/go/ssa.Function.Type",
		"golang.org/x/tools/go/ssa.Function.Signature", "golang.org/x/tools/go/ssa.CallInstruction.Common",
		"golang.org/x/tools/go/ssa.BasicBlock.Parent":
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.Different, X: r, Y: zero})
	}
}

// An interface key or an interface-valued field can hide an incomparable
// dynamic type. Unconditional comparability follows recursively from type.
func staticComparable(t types.Type) bool {
	guard.Depth()
	switch x := t.Underlying().(type) {
	case *types.Array:
		return staticComparable(x.Elem())
	case *types.Struct:
		for i := range x.NumFields() {
			if !staticComparable(x.Field(i).Type()) {
				return false
			}
		}
		return true
	case *types.Interface:
		return false
	}
	return types.Comparable(t)
}

func (f *function) key(v ssa.Value) {
	if staticComparable(v.Type()) {
		return
	}
	if n, ok := v.Type().(*types.Named); ok {
		switch n.Obj().Pkg().Path() {
		case "go/types", "go/ast", "reflect", "golang.org/x/tools/go/ssa":
			f.site(ir.Site{Effect: ir.Foreign, Key: f.external(n.String() + " comparable dynamic value")})
			return
		}
	}
	f.site(ir.Site{Effect: ir.Hashable, X: f.reg(v, comparable), Detail: fmt.Sprintf("dynamic comparability of %s (%s)", v.Name(), v.Type())})
}
