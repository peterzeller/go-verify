package runtimecheck

import (
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Check caller obligations separately from a free promise about the
// library's result. The arity of a constructed tuple or struct is fixed.
func (f *function) requirements(ins ssa.CallInstruction, name string) {
	args := ins.Common().Args
	switch name {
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
