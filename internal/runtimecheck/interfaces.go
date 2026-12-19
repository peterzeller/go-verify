package runtimecheck

import (
	"go/types"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// An unchecked specification can state that a library interface never
// holds a nil pointer, as for trees and type objects. A local conversion can
// still put a typed nil in the very same interface, so check every local
// boxing operation for the concrete type before exploiting the guarantee.
func (p *project) populated(t types.Type) *ir.LibraryType {
	if spec := p.typeSpec(t); spec != nil && spec.Populated {
		return spec
	}
	return nil
}

// nodeName names a pointer to a named type of a package with a populated
// interface specification.
func (p *project) nodeName(t types.Type) *types.TypeName {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	n, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || !p.populatedPackage(n.Obj().Pkg()) {
		return nil
	}
	return n.Obj()
}

func (p *project) populatedPackage(pkg *types.Package) bool {
	if p.lib == nil {
		return false
	}
	for obj, spec := range p.lib.Types {
		if spec != nil && obj != nil && spec.Populated && obj.Pkg() == pkg {
			return true
		}
	}
	return false
}

func (p *project) inspectBox(x *ssa.MakeInterface) {
	if name := p.nodeName(x.X.Type()); name != nil {
		p.boxes[name] = x
	}
}

func (f *function) box(x *ssa.MakeInterface) {
	for _, method := range f.receivers[x] {
		f.publish(slot{argument, method, 0}, f.observe(x.X), "interface receiver")
	}
	if origin := f.boxes[f.nodeName(x.X.Type())]; origin != nil {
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
			name := f.nodeName(a.AssertedType)
			spec := f.populated(a.X.Type())
			if name == nil || spec == nil || f.incoming[types.Unalias(a.X.Type())] {
				return
			}
			f.site(ir.Site{Effect: ir.Foreign, Key: f.external(spec.Name + " populated [unchecked spec]")})
			fact := ir.Fact{Test: ir.Different, X: x, Y: zero}
			if origin := f.boxes[name]; origin != nil {
				fact = f.receives(slot{payload, origin, 0}, x)
			}
			f.when[x] = implication{f.observe(flag), false, fact}
			return
		}
	}
}
