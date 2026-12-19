package runtimecheck

import (
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Library shape contracts describe objects received from a library.
// Constructing a lookalike or replacing a field locally invalidates them.
type metadata struct {
	fabricated map[*types.Named]bool
	written    map[field]bool
	boxed      map[types.Type]bool
}

func newMetadata() *metadata {
	return &metadata{boxed: map[types.Type]bool{}, fabricated: map[*types.Named]bool{}, written: map[field]bool{}}
}

func pointedRecord(t types.Type) *types.Named {
	p, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	n, _ := types.Unalias(p.Elem()).(*types.Named)
	return n
}

func (p *project) untrustedRecord(t types.Type) {
	if n := pointedRecord(t); n != nil && !p.local[n.Obj().Pkg()] {
		p.fabricated[n] = true
	}
}

func (p *project) inspectMetadata() {
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case *ssa.MakeInterface:
					if n := p.record(x.X.Type()); n != nil {
						p.fabricated[n] = true
					}
					if t := x.X.Type(); !strictlyComparable(t) {
						p.boxed[t] = true
					}
				case *ssa.Alloc:
					p.untrustedRecord(x.Type())
				case *ssa.ChangeType:
					p.untrustedRecord(x.Type())
					p.untrustedRecord(x.X.Type())
				case *ssa.IndexAddr:
					p.untrustedRecord(x.Type())
				case *ssa.Store:
					p.untrustedRecord(x.Addr.Type())
					if addr, ok := x.Addr.(*ssa.FieldAddr); ok {
						if k := sequenceField(addr); k.record != nil && !p.local[k.record.Obj().Pkg()] {
							p.written[k] = true
						}
					}
				case *ssa.FieldAddr:
					if !directAccess(x) {
						p.written[sequenceField(x)] = true
					}
				}
			}
		}
	}
}

func strictlyComparable(t types.Type) bool {
	if t == nil {
		return false
	}
	guard.Depth()
	switch x := t.Underlying().(type) {
	case *types.Array:
		return strictlyComparable(x.Elem())
	case *types.Struct:
		for i := range x.NumFields() {
			if !strictlyComparable(x.Field(i).Type()) {
				return false
			}
		}
	case *types.Interface:
		return false
	}
	return types.Comparable(t)
}

// A non-nil interface can still hold an incomparable key. A free contract
// on a compiler interface is insufficient if a local concrete type could
// implement it and carry a slice, map, function or another interface.
func (f *function) knownKeys(t types.Type, iface *types.Interface) bool {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || f.incoming[n] {
		return false
	}
	switch n.Obj().Pkg().Path() {
	case "go/types", "go/ast", "reflect", "golang.org/x/tools/go/ssa":
	default:
		return false
	}
	for concrete := range f.boxed {
		if types.Implements(concrete, iface) {
			return false
		}
	}
	f.site(ir.Site{Effect: ir.Foreign, Key: f.external(n.String() + " comparable dynamic value")})
	return true
}

func (f *function) libraryField(dst *ssa.UnOp, a *ssa.FieldAddr) {
	k := sequenceField(a)
	n := k.record
	if n == nil || f.fabricated[n] || f.written[k] || n.Obj().Pkg() == nil {
		return
	}
	record, ok := n.Underlying().(*types.Struct)
	index := k.index
	if !ok || index < 0 || index >= record.NumFields() {
		return
	}
	q := n.Obj().Pkg().Path() + "." + n.Obj().Name() + "." + record.Field(index).Name()
	const s = "golang.org/x/tools/go/ssa."
	switch q {
	case s + "Store.Addr", s + "Store.Val", s + "FieldAddr.X", s + "Field.X", s + "IndexAddr.X",
		s + "IndexAddr.Index", s + "Index.X", s + "Index.Index", s + "Slice.X", s + "UnOp.X",
		s + "BinOp.X", s + "BinOp.Y", s + "Convert.X", s + "ChangeType.X", s + "ChangeInterface.X",
		s + "TypeAssert.X", s + "TypeAssert.AssertedType", s + "MakeInterface.X", s + "MakeClosure.Fn",
		s + "MapUpdate.Map", s + "MapUpdate.Key", s + "Lookup.Index", s + "CallCommon.Value",
		s + "MakeSlice.Len", s + "MakeSlice.Cap", s + "Function.Signature", s + "Package.Pkg",
		s + "Package.Prog", s + "Panic.X", s + "Next.Iter", s + "If.Cond":
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(q + " present on compiler output")})
		v := f.reg(dst, value)
		f.basis[v] = append(f.basis[v], ir.Fact{Test: ir.Different, X: v, Y: zero})
	}
}
