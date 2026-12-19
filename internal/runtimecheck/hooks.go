package runtimecheck

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

// Unlike synchronous callbacks, an asynchronous callback can outlive its
// caller and run concurrently. Support only detached jobs that read
// immutable captures and call library operations specified as safe for
// concurrent use. No caller recovery or local mutable state.
func (p *project) timer(v ssa.Value) bool {
	fn := p.literal(v)
	if fn == nil || len(fn.Blocks) != 1 {
		return false
	}
	for _, ins := range fn.Blocks[0].Instrs {
		switch x := ins.(type) {
		case *ssa.Return, *ssa.DebugRef:
		case *ssa.UnOp:
			if x.Op != token.MUL || p.store[p.original(x.X)] == nil {
				return false
			}
		case *ssa.Call:
			if spec := p.spec(&x.Call); spec == nil || !spec.Concurrent || p.foreignPackage(&x.Call) == nil {
				return false
			}
		default:
			return false
		}
	}
	return true
}
