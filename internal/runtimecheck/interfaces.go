package runtimecheck

import (
	"go/types"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// These external APIs return trees and type objects. Their non-nil
// interfaces contain populated concrete nodes. A local conversion can
// still put a typed nil in the very same interface, so check every local
// boxing operation for the concrete type before exploiting the guarantee.
func nodeFamily(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil {
		return false
	}
	switch n.Obj().Pkg().Path() {
	case "go/ast", "go/types", "golang.org/x/tools/go/ssa":
		return true
	}
	return false
}

func nodeName(t types.Type) *types.TypeName {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok || !nodeFamily(ptr.Elem()) {
		return nil
	}
	if n, ok := types.Unalias(ptr.Elem()).(*types.Named); ok {
		return n.Obj()
	}
	return nil
}

func (p *project) inspectBox(x *ssa.MakeInterface) {
	if name := nodeName(x.X.Type()); name != nil {
		p.boxes[name] = x
	}
}

func (f *function) box(x *ssa.MakeInterface) {
	for _, method := range f.receivers[x] {
		f.publish(slot{argument, method, 0}, f.observe(x.X), "interface receiver")
	}
	if origin := f.boxes[nodeName(x.X.Type())]; origin != nil {
		f.publish(slot{payload, origin, 0}, f.observe(x.X), "interface payload")
	}
}

type implication struct {
	condition ir.Observation
	whenZero  bool
	fact      ir.Fact
}

func (i implication) enabled(fs facts) bool {
	if !i.whenZero {
		return fs.nonzero(i.condition)
	}
	for _, g := range fs {
		if g.Test == ir.Equal && (g.X == i.condition && g.Y == zero || g.X == zero && g.Y == i.condition) {
			return true
		}
	}
	return false
}

func (f *function) extract(e *ssa.Extract) {
	if e.Index != 0 {
		return
	}
	a, ok := e.Tuple.(*ssa.TypeAssert)
	if !ok || !a.CommaOk {
		return
	}
	refs := a.Referrers()
	if refs == nil {
		return
	}
	for _, use := range *refs {
		if flag, ok := use.(*ssa.Extract); ok && flag.Tuple == a && flag.Index == 1 {
			x := f.observe(e)
			// A type parameter has an interface constraint, but the
			// instantiated result can still be a nil pointer or a zero.
			if _, generic := types.Unalias(a.AssertedType).(*types.TypeParam); generic {
				return
			}
			if _, iface := a.AssertedType.Underlying().(*types.Interface); iface {
				f.when[x] = implication{f.observe(flag), false, ir.Fact{Test: ir.Different, X: x, Y: zero}}
				return
			}
			name := nodeName(a.AssertedType)
			if name == nil || !nodeFamily(a.X.Type()) || f.incoming[types.Unalias(a.X.Type())] {
				return
			}
			f.site(ir.Site{Effect: ir.Foreign, Key: f.external(name.Pkg().Path() + "." + name.Name() + " populated dynamic node")})
			fact := ir.Fact{Test: ir.Different, X: x, Y: zero}
			if origin := f.boxes[name]; origin != nil {
				fact = f.receives(slot{payload, origin, 0}, x)
			}
			f.when[x] = implication{f.observe(flag), false, fact}
			return
		}
	}
}
