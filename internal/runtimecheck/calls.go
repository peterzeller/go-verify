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
	if sig, ok := obj.Type().(*types.Signature); ok {
		if recv := sig.Recv(); recv != nil {
			t := recv.Type()
			if ptr, ok := t.(*types.Pointer); ok {
				t = ptr.Elem()
			}
			if n, ok := t.(*types.Named); ok {
				name = n.Obj().Name() + "." + name
			}
		}
	}
	return obj.Pkg().Path() + "." + name
}

func imported(c *ssa.CallCommon) string {
	if method := c.Method; method != nil {
		if method.Pkg() == nil && method.Name() == "Error" {
			return "error.Error"
		}
		return symbol(method)
	}
	if fn := c.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok {
			return symbol(obj)
		}
		if pkg := fn.Pkg; pkg != nil && fn.Name() == "init" {
			return pkg.Pkg.Path() + ".init"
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
			if read, ok := ins.(*ssa.Call); ok && f.getters[target] && len(args) > 0 {
				f.element(read, args[0])
			}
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
	value := c.Value
	if value == nil {
		f.err(ins, "call without a callee")
		return
	}
	f.check(ir.Invoke, value, "nil function or interface")
	if c.IsInvoke() {
		f.invoke(ins)
		return
	}
	if param, ok := c.Value.(*ssa.Parameter); ok && len(f.borrowed[param]) > 0 {
		for _, fn := range f.borrowed[param] {
			f.bindCall(guard.Ptr(fn), c.Args, 0)
		}
		return
	}
	if e, ok := c.Value.(*ssa.Extract); ok && e.Index == 1 {
		if call, ok := e.Tuple.(*ssa.Call); ok && isImported(&call.Call, "context", "WithTimeout") {
			f.site(ir.Site{Effect: ir.Foreign, Key: f.external("context.WithTimeout cancel")})
			return
		}
	}
	if fn, ok := c.Value.(*ssa.Call); ok && iterator(imported(&fn.Call)) {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(imported(&fn.Call) + " result")})
		for _, v := range c.Args {
			f.callback(v, imported(&fn.Call))
		}
		return
	}
	if load, ok := c.Value.(*ssa.UnOp); ok {
		if init := f.store[f.original(load.X)]; init != nil {
			if closure, ok := init.Val.(*ssa.MakeClosure); ok {
				if fn, ok := closure.Fn.(*ssa.Function); ok && f.entries[fn] != 0 {
					f.activate(fn, c.Args)
					f.outputs(ins, fn, false)
					return
				}
			}
		}
	}
	targets := 0
	for _, target := range f.order {
		if f.taken[target] && types.Identical(target.Signature, c.Signature()) {
			if target.Signature.Recv() == nil {
				f.activate(target, c.Args)
			} else {
				f.activate(target, nil)
			}
			targets++
		}
	}
	// A callback supplied by an external client can also have local
	// implementations. Keep all the local edges and obligations above.
	if t, ok := types.Unalias(value.Type()).(*types.Named); ok && f.externalHooks[t.Obj()] {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external("client callback " + t.Obj().String())})
	} else if targets == 0 {
		f.err(ins, "unresolved function value "+value.Name())
	}
}

func (f *function) activate(target *ssa.Function, args []ssa.Value) {
	if target == nil || f.entries[target] == 0 {
		f.err(f.current, "no linked target")
		return
	}
	f.site(ir.Site{Effect: ir.Activate, Key: f.entries[target], Detail: "recursive call to " + target.String()})
	f.bindCall(target, args, 0)
	for i, v := range target.Params {
		if len(f.borrowed[v]) > 0 && i < len(args) {
			if child := f.literal(args[i]); child != nil {
				f.site(ir.Site{Effect: ir.Activate, Key: f.entries[child], Detail: "recursive call to " + child.String()})
			}
		}
	}
}
func (f *function) bindCall(target *ssa.Function, args []ssa.Value, start int) {
	f.propagate(target)
	for i, v := range target.Params {
		if i >= start && nullable(v.Type()) {
			actual := zero
			if j := i - start; j >= 0 && j < len(args) {
				actual = f.observe(args[j])
			}
			f.publish(slot{argument, target, i}, actual, "parameter of "+target.String())
		}
	}
}

func (f *function) closure(c *ssa.MakeClosure) {
	fn, ok := c.Fn.(*ssa.Function)
	if !ok || fn == nil {
		f.err(c, "unknown closure")
		return
	}
	bindings := c.Bindings
	if target := f.localFn(fn); target == fn {
		for i, v := range bindings {
			if v == nil {
				f.err(c, "missing capture")
				continue
			}
			if nullable(v.Type()) {
				f.publish(slot{capture, fn, i}, f.observe(v), "closure capture")
			}
		}
	} else if target != nil && target.Signature.Recv() != nil {
		if len(bindings) != 1 {
			f.err(c, "unknown bound receiver")
			return
		}
		f.publish(slot{argument, target, 0}, f.observe(bindings[0]), "bound receiver")
	}
}

func (f *function) callback(v ssa.Value, name string) {
	if v == nil {
		f.err(f.current, "missing callback argument")
		return
	}
	if _, ok := v.Type().Underlying().(*types.Signature); !ok {
		return
	}
	switch name {
	case "time.AfterFunc":
		if !f.timer(v) {
			f.err(f.current, "unsupported asynchronous callback")
		}
	case "context.AfterFunc", "runtime.SetFinalizer", "runtime.AddCleanup":
		f.err(f.current, "unsupported asynchronous callback")
	}
	switch name {
	case "go/types.TypeString", "go/scanner.Scanner.Init":
	default:
		f.check(ir.Invoke, v, "nil callback to "+name)
	}
	if name == "sync.OnceValue" {
		return
	}
	switch x := v.(type) {
	case *ssa.MakeClosure:
		if fn, ok := x.Fn.(*ssa.Function); ok {
			if target := f.localFn(fn); target != nil {
				if name == "go/types.Struct.Fields" || name == "go/types.Tuple.Variables" {
					f.site(ir.Site{Effect: ir.Activate, Key: f.entries[target], Detail: "recursive call to " + target.String()})
					f.propagate(target)
					for i := range target.Params {
						f.publish(slot{argument, target, i}, one, "library iterator element")
					}
				} else {
					f.activate(target, nil)
				}
			}
		}
	case *ssa.Function:
		if target := f.localFn(x); target != nil {
			f.activate(target, nil)
		}
	default:
		if !isNil(v) {
			for _, fn := range f.order {
				if f.taken[fn] && types.Identical(fn.Signature, v.Type().Underlying()) {
					f.activate(fn, nil)
				}
			}
		}
	}
}

func (f *function) builtin(ins ssa.CallInstruction, name string) {
	c := ins.Common()
	switch name {
	case "len", "cap", "min", "max", "real", "imag", "complex", "recover", "clear", "copy", "print", "println":
	case "append":
		f.appendSlice(ins)
	case "ssa:wrapnilchk":
		f.check(ir.Dereference, guard.At(c.Args, 0), "nil implicit value receiver")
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
	f.requirements(ins, name)
	f.hooks(ins, name)
	for _, v := range ins.Common().Args {
		f.callback(v, name)
	}
	f.site(ir.Site{Effect: ir.Foreign, Key: f.external(name)})
	if f.libraryResults(ins.Common()) {
		f.outputs(ins, nil, true)
	}
}

func (f *function) outputs(ins ssa.CallInstruction, target *ssa.Function, external bool) {
	c, ok := ins.(*ssa.Call)
	if !ok {
		return
	}
	name := imported(&c.Call)
	out := func(v ssa.Value, index int) {
		if external {
			f.libraryValue(v, name, index)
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
	if name == "context.WithTimeout" && index == 1 {
		x := f.observe(v)
		f.basis[x] = append(f.basis[x], ir.Fact{Test: ir.Different, X: x, Y: zero})
	}
	if index != 0 {
		return
	}
	r := f.observe(v)
	switch name {
	case "os.Stat", "os.Lstat", "os.Open", "os.OpenFile", "os/exec.Cmd.StdoutPipe", "os/exec.Cmd.StdinPipe", "go/parser.ParseFile":
		if e, ok := v.(*ssa.Extract); ok {
			if call, ok := e.Tuple.(*ssa.Call); ok {
				if err := projection(call, 1); err != nil {
					f.when[r] = implication{f.observe(err), true, ir.Fact{Test: ir.Different, X: r, Y: zero}}
				}
			}
		}
	case "go/types.Struct.NumFields", "go/types.Tuple.Len", "reflect.Value.Len", "reflect.Value.Cap",
		"reflect.Value.NumField", "reflect.Type.Bits", "reflect.Type.NumField", "go/types.Signature.TypeParams.Len", "go/types.Basic.Kind":
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.AtMost, X: zero, Y: r})
	case "encoding/json.NewDecoder", "encoding/json.NewEncoder", "bytes.NewReader", "strings.NewReader", "bufio.NewReader",
		"go/types.object.Type", "go/types.NewTypeName", "go/types.NewChecker", "go/types.NewPkgName", "go/ast.NewIdent", "go/types.Func.Signature",
		"golang.org/x/tools/go/ssa.Alloc.Type", "golang.org/x/tools/go/ssa.Const.Type",
		"golang.org/x/tools/go/ssa.Global.Type", "golang.org/x/tools/go/ssa.Parameter.Type",
		"golang.org/x/tools/go/ssa.FreeVar.Type", "golang.org/x/tools/go/ssa.register.Type",
		"golang.org/x/tools/go/ssa.Instruction.Block", "golang.org/x/tools/go/ssa.anInstruction.Block",
		"golang.org/x/tools/go/ssa.register.Block",
		"go/ast.Preorder", "maps.Keys", "slices.Backward", "slices.Chunk", "go/types.Tuple.Variables",
		"go/types.Struct.Fields", "sync.OnceValue", "go/token.NewFileSet", "go/token.FileSet.AddFile",
		"go/types.NewFunc", "go/types.NewMethodSet", "go/types.NewPackage", "go/types.NewSignatureType", "go/types.NewVar", "go/types.NewStruct",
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
func (f *function) comparableType(t types.Type) bool {
	if t == nil {
		return false
	}
	guard.Depth()
	switch x := t.Underlying().(type) {
	case *types.Array:
		return f.comparableType(x.Elem())
	case *types.Struct:
		for i := range x.NumFields() {
			if !f.comparableType(x.Field(i).Type()) {
				return false
			}
		}
		return true
	case *types.Interface:
		return f.knownKeys(t, x)
	}
	return types.Comparable(t)
}

func (f *function) key(v ssa.Value) {
	if v == nil {
		f.err(f.current, "missing key")
		return
	}
	if f.comparableType(v.Type()) {
		return
	}
	f.byCases(ir.Site{Effect: ir.Hashable, X: f.reg(v, comparable), Detail: fmt.Sprintf("dynamic comparability of %s (%s)", v.Name(), v.Type())})
}
