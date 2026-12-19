package runtimecheck

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Libraries can call back into Go even without an explicit func argument.
// Include every local implementation of a protocol that the operation can
// invoke, including implementations nested inside interfaces and containers.
func (f *function) hooks(ins ssa.CallInstruction, name string) {
	var methods []string
	switch {
	case strings.HasPrefix(name, "fmt."):
		methods = []string{"Read", "Write", "ReadRune", "UnreadRune"}
		if !basicFormat(ins.Common()) {
			methods = append(methods, "String", "Error", "GoString", "Format", "Scan")
		}
	case name == "io.Copy" || name == "io.CopyBuffer" || name == "io.CopyN" || name == "io.ReadAll":
		methods = []string{"Read", "Write", "WriteTo", "ReadFrom"}
	case name == "encoding/json.Marshal" || name == "encoding/json.MarshalIndent" || name == "encoding/json.Encoder.Encode":
		methods = []string{"MarshalJSON", "MarshalText"}
	case name == "encoding/json.Unmarshal" || name == "encoding/json.Decoder.Decode":
		methods = []string{"UnmarshalJSON", "UnmarshalText"}
	case name == "errors.Is" || name == "errors.As" || name == "errors.Unwrap":
		methods = []string{"Is", "As", "Unwrap"}
	case name == "sort.Sort" || name == "sort.Stable" || name == "sort.IsSorted":
		methods = []string{"Len", "Less", "Swap"}
	case name == "reflect.Value.Call" || name == "reflect.Value.CallSlice":
		args := ins.Common().Args
		if len(args) == 0 || !f.clientTarget(args[0]) {
			f.err(ins, "reflective call requires a client-supplied target")
		} else {
			f.site(ir.Site{Effect: ir.Foreign, Key: f.external("reflected client target")})
		}
		return
	default:
		return
	}
	for _, fn := range f.order {
		if fn.Pkg == nil || fn.Signature.Recv() == nil || !slices.Contains(methods, fn.Name()) {
			continue
		}
		saved := f.catches
		// The formatter recovers panics in formatting methods. As with all
		// handlers, this can absorb a diagnostic, never a runtime fault.
		if strings.HasPrefix(name, "fmt.") && (fn.Name() == "String" || fn.Name() == "Format" || fn.Name() == "Error" || fn.Name() == "GoString") {
			f.catches = true
		}
		f.activate(fn, nil)
		f.catches = saved
	}
}

// Only the external caller provides the reflected function. Immediately
// follow ValueOf and at most one call to a non-escaping local helper.
// A single local supplier of a different provenance invalidates the rule.
func (p *project) clientTarget(v ssa.Value) bool {
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		if def := p.store[p.original(load.X)]; def != nil {
			v = def.Val
		}
	}
	if p.clientValueOf(v) {
		return true
	}
	param, ok := v.(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || p.taken[fn] || p.public[fn] || fn.Signature.Recv() != nil {
		return false
	}
	i := slices.Index(fn.Params, param)
	if i < 0 {
		return false
	}
	found := false
	for _, caller := range p.order {
		for _, b := range caller.Blocks {
			for _, ins := range b.Instrs {
				call, ok := ins.(ssa.CallInstruction)
				if !ok || p.localFn(call.Common().StaticCallee()) != fn {
					continue
				}
				args := call.Common().Args
				if i >= len(args) || !p.clientValueOf(args[i]) {
					return false
				}
				found = true
			}
		}
	}
	return found
}

func (p *project) clientValueOf(v ssa.Value) bool {
	call, ok := v.(*ssa.Call)
	if !ok || call == nil || !isImported(&call.Call, "reflect", "ValueOf") || len(call.Call.Args) != 1 {
		return false
	}
	param, ok := call.Call.Args[0].(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || !p.public[fn] || p.taken[fn] || fn.Signature.Recv() != nil {
		return false
	}
	for _, caller := range p.order {
		for _, b := range caller.Blocks {
			for _, ins := range b.Instrs {
				if c, ok := ins.(ssa.CallInstruction); ok && p.localFn(c.Common().StaticCallee()) == fn {
					return false
				}
			}
		}
	}
	return true
}

// Unlike synchronous callbacks, timer callbacks can outlive their caller.
// Support only detached jobs that read immutable captures and call the
// concurrency-safe process API. No caller recovery or local mutable state.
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
			if !isImported(&x.Call, "os", "Process.Kill") {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func iterator(name string) bool {
	switch name {
	case "go/types.Struct.Fields", "go/types.Tuple.Variables", "go/ast.Preorder", "maps.Keys", "slices.Backward", "slices.Chunk":
		return true
	}
	return false
}

// An unnamed primitive cannot implement a formatting method. A common
// String method formats individual numeric or string fields of its receiver.
func basicFormat(c *ssa.CallCommon) bool {
	args := c.Args
	if len(args) == 0 {
		return false
	}
	last := args[len(args)-1]
	if isNil(last) {
		return true
	}
	values, ok := arguments(last)
	if !ok {
		return false
	}
	for _, store := range values {
		if store == nil || store.Val == nil {
			return false
		}
		actual := unbox(store.Val)
		if actual == nil {
			return false
		}
		if _, ok := types.Unalias(actual.Type()).(*types.Basic); !ok {
			return false
		}
	}
	return true
}
