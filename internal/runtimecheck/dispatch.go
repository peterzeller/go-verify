package runtimecheck

import (
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// The compiler can insert a load before entering a value-receiver method,
// or traverse embedded pointer fields to reach a promoted method. These
// are executable instructions. Link the SSA wrappers like any other body.
type dispatch struct {
	foreignMethods map[*ssa.CallCommon][]*types.Func
	invokes        map[*ssa.CallCommon][]*ssa.Function
	receivers      map[*ssa.MakeInterface][]*ssa.Function
}

func newDispatch() *dispatch {
	return &dispatch{foreignMethods: map[*ssa.CallCommon][]*types.Func{}, invokes: map[*ssa.CallCommon][]*ssa.Function{}, receivers: map[*ssa.MakeInterface][]*ssa.Function{}}
}

func (p *project) generated(fn *ssa.Function) {
	if fn == nil || p.entries[fn] != 0 || len(fn.Blocks) == 0 {
		return
	}
	if o := fn.Origin(); o != nil {
		if p.localFn(o) == nil {
			return
		}
	} else if fn.Pkg != nil || fn.Object() == nil {
		return
	}
	p.Generated++
	p.add(fn)
}

func (p *project) linkMethods() {
	var boxes []*ssa.MakeInterface
	var calls []*ssa.CallCommon
	for i := 0; i < len(p.order); i++ {
		fn := p.order[i]
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case *ssa.MakeInterface:
					if _, abstract := x.X.Type().Underlying().(*types.Interface); !abstract {
						boxes = append(boxes, x)
						for _, c := range calls {
							p.resolve(fn.Prog, c, x)
						}
					}
				case ssa.CallInstruction:
					c := x.Common()
					if c.IsInvoke() {
						calls = append(calls, c)
						for _, box := range boxes {
							p.resolve(fn.Prog, c, box)
						}
					}
				}
				for _, op := range ins.Operands(nil) {
					if op != nil {
						if wrapper, ok := (*op).(*ssa.Function); ok {
							p.generated(wrapper)
						}
					}
				}
			}
		}
	}
}

// Resolve interface calls by the method set of each possible dynamic type.
// A local implementation is still local when the interface is imported.
// Its receiver comes from the boxing operation and can be a typed nil.
func (p *project) resolve(prog *ssa.Program, c *ssa.CallCommon, box *ssa.MakeInterface) {
	if prog == nil || c == nil || box == nil {
		return
	}
	receiver, decl := c.Value, c.Method
	if receiver == nil || decl == nil {
		p.unsupported(c.Pos(), "missing method or receiver")
		return
	}
	if exact, ok := receiver.(*ssa.MakeInterface); ok && exact != box {
		return
	}
	iface, ok := receiver.Type().Underlying().(*types.Interface)
	t := box.X.Type()
	if !ok || !types.Implements(t, iface) {
		return
	}
	sel := types.NewMethodSet(t).Lookup(decl.Pkg(), decl.Name())
	if sel == nil || sel.Kind() != types.MethodVal {
		p.unsupported(c.Pos(), "missing method on %s", t)
		return
	}
	method := prog.MethodValue(sel)
	if method == nil {
		p.unsupported(c.Pos(), "unresolved method on %s", t)
		return
	}
	p.generated(method)
	target := p.localFn(method)
	if target == nil {
		obj, ok := method.Object().(*types.Func)
		if !ok || obj == nil || obj.Pkg() == nil || p.localPath(obj.Pkg().Path()) {
			p.unsupported(c.Pos(), "unlinked implementation on %s", t)
			return
		}
		if !slices.Contains(p.foreignMethods[c], obj.Origin()) {
			p.foreignMethods[c] = append(p.foreignMethods[c], obj.Origin())
		}
		return
	}
	if !slices.Contains(p.invokes[c], target) {
		p.invokes[c] = append(p.invokes[c], target)
	}
	if !slices.Contains(p.receivers[box], target) {
		p.receivers[box] = append(p.receivers[box], target)
	}
}

func (f *function) invoke(ins ssa.CallInstruction) {
	c := ins.Common()
	for _, fn := range f.invokes[c] {
		if fn == nil {
			f.err(ins, "missing implementation")
			continue
		}
		f.site(ir.Site{Effect: ir.Activate, Key: f.entries[fn], Detail: "recursive call to " + fn.String()})
		f.bindCall(fn, c.Args, 1)
	}
	for _, obj := range f.foreignMethods[c] {
		var spec *ir.LibraryFunction
		if f.lib != nil {
			spec = f.lib.Functions[obj]
		}
		if spec == nil {
			f.err(ins, "library method "+symbol(obj)+" needs an unchecked specification")
			continue
		}
		// The effects of the dynamic call are those of the interface
		// method: none for a local interface, its specification for a
		// library one. They must cover the effects of the implementation.
		var iface *ir.LibraryFunction
		if c.Method != nil && !f.local[c.Method.Pkg()] {
			iface = f.spec(c)
		}
		if !covers(iface, spec) {
			f.err(ins, "the interface method does not cover the effects of library method "+spec.Name)
			continue
		}
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(spec.Name + " [unchecked spec]")})
	}
	if c.Method != nil && !f.local[c.Method.Pkg()] {
		f.foreign(ins)
	} else if len(f.invokes[c]) == 0 && len(f.foreignMethods[c]) == 0 {
		f.err(ins, "unresolved interface method")
	}
}

// An interface declared in a library can also be implemented locally.
// In that case the library's promise about results would be insufficient.
// A compiler-generated promotion wrapper can forward the promise when it
// directly invokes the imported method.
func (p *project) libraryResults(c *ssa.CallCommon) bool {
	for _, fn := range p.invokes[c] {
		if fn == nil || fn.Pkg != nil || len(fn.Blocks) != 1 {
			return false
		}
		forwarded := false
		for _, ins := range fn.Blocks[0].Instrs {
			if call, ok := ins.(*ssa.Call); ok {
				if _, builtin := call.Call.Value.(*ssa.Builtin); builtin {
					continue
				}
				callee := call.Call.StaticCallee()
				if callee == nil || p.localFn(callee) != nil || callee.Object() != fn.Object() {
					return false
				}
				forwarded = true
			}
		}
		if !forwarded {
			return false
		}
	}
	return true
}

// covers reports whether the specification of an interface method admits
// every effect of an implementation's specification. Requirements of the
// implementation are not checked at a dynamic call, so it must have none.
func covers(iface, impl *ir.LibraryFunction) bool {
	if impl == nil || len(impl.Requires) != 0 {
		return false
	}
	if iface == nil {
		return !impl.Calls.Any && len(impl.Calls.Methods)+len(impl.Calls.Params)+len(impl.Writes)+len(impl.Retains) == 0
	}
	subset := func(xs, ys []int) bool {
		for _, x := range xs {
			if !slices.Contains(ys, x) {
				return false
			}
		}
		return true
	}
	for _, m := range impl.Calls.Methods {
		if !iface.Calls.Any && !slices.Contains(iface.Calls.Methods, m) {
			return false
		}
	}
	return (iface.Calls.Any || !impl.Calls.Any && subset(impl.Calls.Params, iface.Calls.Params)) &&
		subset(impl.Writes, iface.Writes) && subset(impl.Retains, iface.Retains)
}
