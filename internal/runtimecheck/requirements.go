package runtimecheck

import (
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Check caller obligations separately from a free promise about the
// library's result. The arity of a constructed tuple or struct is fixed.
func (f *function) requirements(ins ssa.CallInstruction, name string) {
	args := ins.Common().Args
	switch name {
	case "go/scanner.Scanner.Init":
		f.scannerInit(ins)
	case "go/scanner.Scanner.Scan":
		if len(args) == 0 || !f.readyScanner(args[0], ins) {
			f.err(ins, "scanner readiness and exclusive access")
		}
	case "go/token.File.PositionFor":
		if len(args) > 0 {
			f.check(ir.Dereference, args[0], "nil position file")
		}
	case "go/types.Struct.Field", "go/types.Tuple.At":
		if len(args) != 2 {
			f.err(ins, "expected metadata receiver and index")
			return
		}
		f.site(ir.Site{Effect: ir.Index, X: f.observe(args[1]), Y: f.reg(args[0], arity), Detail: name + " index"})
	case "slices.Chunk", "math/rand.Rand.Intn", "math/rand.Rand.Int31n", "math/rand.Rand.Int63n", "math/rand.Intn", "math/rand.Int31n", "math/rand.Int63n":
		if len(args) == 0 {
			f.err(ins, "expected a bound")
			return
		}
		f.site(ir.Site{Effect: ir.Index, X: zero, Y: f.observe(args[len(args)-1]), Detail: name + " requires a positive bound"})
	}
}

// A scanner must be initialized with a file of the right size. Aliasing
// the scanner through another pointer could reset its progress measure.
// Require a fresh allocation, one dominating Init and no other exposure.
func initializedScanner(value ssa.Value, use ssa.Instruction) bool {
	a, ok := value.(*ssa.Alloc)
	if !ok || a == nil {
		return false
	}
	refs := a.Referrers()
	if refs == nil {
		return false
	}
	ready := false
	for _, ref := range *refs {
		if ref == use {
			continue
		}
		init, ok := ref.(*ssa.Call)
		if !ok || !isImported(&init.Call, "go/scanner", "Scanner.Init") || ready || !precedes(init, use) {
			return false
		}
		ready = true
	}
	return ready
}

func (p *project) readyScanner(v ssa.Value, scan ssa.CallInstruction) bool {
	if initializedScanner(v, scan) {
		return true
	}
	param, ok := v.(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || p.public[fn] || p.taken[fn] || fn.Signature.Recv() != nil {
		return false
	}
	refs := param.Referrers()
	if refs == nil || len(*refs) != 1 {
		return false
	}
	i := slices.Index(fn.Params, param)
	if i < 0 {
		return false
	}
	found := false
	for _, caller := range p.order {
		for _, block := range caller.Blocks {
			for _, ins := range block.Instrs {
				c, ok := ins.(ssa.CallInstruction)
				if !ok || p.localFn(c.Common().StaticCallee()) != fn {
					continue
				}
				args := c.Common().Args
				if i >= len(args) || !initializedScanner(args[i], ins) {
					return false
				}
				found = true
			}
		}
	}
	return found
}

func (f *function) scannerInit(ins ssa.CallInstruction) {
	args := ins.Common().Args
	if len(args) != 5 {
		f.err(ins, "expected scanner initialization arguments")
		return
	}
	file, ok := args[1].(*ssa.Call)
	if !ok || !isImported(&file.Call, "go/token", "FileSet.AddFile") {
		f.err(ins, "missing scanner file allocation")
		return
	}
	params := file.Call.Args
	if len(params) != 4 || f.observe(params[3]) != f.size(args[2], length) {
		f.err(ins, "scanner file size must match source length")
		return
	}
	f.check(ir.Dereference, args[0], "nil scanner")
	f.check(ir.Dereference, args[1], "nil scanner file")
}
