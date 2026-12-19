package runtimecheck

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"golang.org/x/tools/go/ssa"
)

// Package initialization holds full permission to the package's globals.
// Afterwards a global and the memory reached through it are frozen: any
// function may read them, and writes are rejected. This checks writes
// whose address is derived from a global through fields, elements and
// loads. Writes through an address that escaped elsewhere are covered by
// the permission ledger.

// frozenRoot returns the local global that addr is derived from.
func (p *project) frozenRoot(v ssa.Value) *ssa.Global {
	guard.Depth()
	switch x := p.original(v).(type) {
	case *ssa.Global:
		if x.Pkg != nil && p.local[x.Pkg.Pkg] {
			return x
		}
	case *ssa.FieldAddr:
		return p.frozenRoot(x.X)
	case *ssa.IndexAddr:
		return p.frozenRoot(x.X)
	case *ssa.Field:
		return p.frozenRoot(x.X)
	case *ssa.Index:
		return p.frozenRoot(x.X)
	case *ssa.Slice:
		return p.frozenRoot(x.X)
	case *ssa.UnOp:
		if x.Op == token.MUL {
			return p.frozenRoot(x.X)
		}
	}
	return nil
}

// initializes reports whether fn is an initializer of pkg: the package
// initializer or a func init declaration.
func initializes(fn *ssa.Function, pkg *ssa.Package) bool {
	if fn == nil || fn.Pkg != pkg || fn.Parent() != nil || fn.Signature.Recv() != nil {
		return false
	}
	return fn.Name() == "init" || strings.HasPrefix(fn.Name(), "init#")
}

// frozen rejects a write through addr after initialization.
func (f *function) frozen(ins ssa.Instruction, addr ssa.Value, what string) {
	if g := f.frozenRoot(addr); g != nil && !initializes(f.fn, g.Pkg) {
		f.err(ins, what+" writes global "+guard.Ptr(guard.Ptr(g.Pkg).Pkg).Path()+"."+g.Name()+", which is frozen after initialization")
	}
}

// shared reports whether a value of type t can give access to memory that
// another holder of the value can also reach.
func shared(t types.Type) bool {
	guard.Depth()
	if t == nil {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Basic, *types.Signature:
		return false
	case *types.Array:
		return shared(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if shared(u.Field(i).Type()) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if shared(u.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return true
}

// trustedGlobals rejects a global that a trusted body writes after
// initialization when checked code also uses it: no specification can
// state that write, so the checked code could rely on a stale value. A
// global that only trusted bodies use is their private state.
func (p *project) trustedGlobals() {
	written := map[*ssa.Global]*ssa.Function{}
	used := map[*ssa.Global]bool{}
	for _, fn := range p.order {
		trusted := p.isTrusted(fn)
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if trusted {
					var addr ssa.Value
					switch x := ins.(type) {
					case *ssa.Store:
						addr = x.Addr
					case *ssa.MapUpdate:
						addr = x.Map
					case ssa.CallInstruction:
						// A trusted body may pass a global to a library call that writes it.
						for _, arg := range x.Common().Args {
							if g := p.frozenRoot(arg); g != nil && arg != nil && shared(arg.Type()) {
								written[g] = fn
							}
						}
					}
					if g := p.frozenRoot(addr); g != nil && addr != nil && !initializes(fn, g.Pkg) {
						written[g] = fn
					}
					continue
				}
				if initializes(fn, fn.Pkg) {
					continue
				}
				for _, op := range ins.Operands(nil) {
					if op != nil {
						if g, ok := (*op).(*ssa.Global); ok {
							used[g] = true
						}
					}
				}
			}
		}
	}
	var found []string
	for g, by := range written {
		if used[g] {
			found = append(found, fmt.Sprintf("trusted body %s writes global %s, which checked code uses", by.String(), g.Name()))
		}
	}
	slices.Sort(found)
	p.Unsupported = append(p.Unsupported, found...)
}
