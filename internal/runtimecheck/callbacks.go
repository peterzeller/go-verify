package runtimecheck

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// If an ordinary function invokes a callback directly and never saves it,
// the callback is a child activation of the supplying caller. This keeps
// unrelated invocations of e.g. a traversal helper out of each other's
// recursion cycles. The argument checks stay at the actual invocation.
func directOnly(v *ssa.Parameter) bool {
	refs := v.Referrers()
	if refs == nil || len(*refs) == 0 {
		return false
	}
	for _, ins := range *refs {
		c, ok := ins.(ssa.CallInstruction)
		if !ok || c.Common().Value != v || slices.Contains(c.Common().Args, ssa.Value(v)) {
			return false
		}
	}
	return true
}

func (p *project) literal(v ssa.Value) *ssa.Function {
	switch x := v.(type) {
	case *ssa.MakeClosure:
		if fn, ok := x.Fn.(*ssa.Function); ok && p.entries[fn] != 0 {
			return fn
		}
	case *ssa.Function:
		if p.entries[x] != 0 {
			return x
		}
	}
	return nil
}

func (p *project) callbacks() {
	escapes := map[*ssa.Parameter]bool{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				call, ok := ins.(ssa.CallInstruction)
				if !ok {
					continue
				}
				c := call.Common()
				if len(c.Args) == 1 {
					if closure, ok := c.Args[0].(*ssa.MakeClosure); ok {
						p.iteratorProtocol(fn, c.Value, closure)
					}
				}
				target := p.localFn(c.StaticCallee())
				if target == nil || p.public[target] || p.taken[target] || target.Signature.Recv() != nil {
					continue
				}
				args := c.Args
				for i, param := range target.Params {
					if _, ok := param.Type().Underlying().(*types.Signature); !ok {
						continue
					}
					if i >= len(args) || !directOnly(param) {
						escapes[param] = true
						continue
					}
					if body := p.literal(args[i]); body != nil {
						p.borrowed[param] = append(p.borrowed[param], body)
					} else {
						escapes[param] = true
					}
				}
			}
		}
	}
	for param := range escapes {
		delete(p.borrowed, param)
	}
}

// The compiler generates defensive panics for invoking yield after it
// returns false and for swallowing a panic in yield. Require a known
// iterator contract before treating either edge as impossible.
func (p *project) iteratorProtocol(fn *ssa.Function, v ssa.Value, c *ssa.MakeClosure) {
	yield, ok := c.Fn.(*ssa.Function)
	if !ok || yield == nil || yield.Synthetic != "range-over-func yield" {
		return
	}
	generator, ok := v.(*ssa.Call)
	if !ok {
		p.unsupported(fn.Pos(), "range over an uncontracted function")
		return
	}
	name := imported(&generator.Call)
	switch name {
	case "go/types.Struct.Fields", "go/types.Tuple.Variables", "go/ast.Preorder", "maps.Keys", "slices.Backward", "slices.Chunk":
		p.protocol[fn] = true
		p.protocol[yield] = true
	default:
		p.unsupported(fn.Pos(), "range over uncontracted iterator %s", name)
	}
}

// A once-created function runs the supplied closure on demand, never
// during registration. Match a single write in package initialization,
// with no escape of the variable's address or calls back into the package.
func (p *project) globals() {
	invalid := map[*ssa.Global]bool{}
	busy := map[*ssa.Package]bool{}
	assignments := map[*ssa.Global]*ssa.Store{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if fn.Name() == "init" {
					if call, ok := ins.(ssa.CallInstruction); ok {
						c := call.Common()
						if callee := c.StaticCallee(); callee == nil || callee.Pkg == fn.Pkg {
							busy[fn.Pkg] = true
						}
						for _, arg := range c.Args {
							if arg == nil {
								busy[fn.Pkg] = true
								continue
							}
							if _, ok := arg.Type().Underlying().(*types.Signature); ok && !isImported(c, "sync", "OnceValue") {
								busy[fn.Pkg] = true
							}
						}
					}
				}
				for _, operand := range ins.Operands(nil) {
					if operand == nil {
						continue
					}
					g, ok := (*operand).(*ssa.Global)
					if !ok || g == nil {
						continue
					}
					switch x := ins.(type) {
					case *ssa.Store:
						if x.Addr == g && fn.Name() == "init" && fn.Pkg == g.Pkg && assignments[g] == nil {
							assignments[g] = x
							continue
						}
					case *ssa.UnOp:
						if x.Op == token.MUL && fn.Name() != "init" {
							continue
						}
					}
					invalid[g] = true
				}
			}
		}
	}
	for g, init := range assignments {
		if g != nil && g.Pkg != nil && (p.linked[g.Pkg.Pkg] || !token.IsExported(g.Name())) && !invalid[g] && !busy[g.Pkg] {
			p.store[g] = init
		}
	}
}
