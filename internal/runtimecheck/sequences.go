package runtimecheck

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Track slices of references stored in records. The zero value contains
// no elements. For a local append-only slice, every new element is a
// separate publication. An escaping backing array loses the refinement.
type sequences struct {
	getters          map[*ssa.Function]bool
	sequence         map[field]slot
	importedElements map[field]string
	elements         map[*ssa.Store]slot
}

func sequenceField(a *ssa.FieldAddr) field {
	ptr, ok := types.Unalias(a.X.Type()).(*types.Pointer)
	if !ok {
		return field{}
	}
	n, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || n.TypeParams().Len() != 0 {
		return field{}
	}
	return field{n, a.Field}
}

func loadedField(v ssa.Value) field {
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		if addr, ok := load.X.(*ssa.FieldAddr); ok {
			return sequenceField(addr)
		}
	}
	return field{}
}

func lenOrCap(c *ssa.Call) bool {
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (b.Name() == "len" || b.Name() == "cap")
}

func readsElement(addr *ssa.IndexAddr) bool {
	uses := addr.Referrers()
	if uses == nil {
		return false
	}
	for _, ins := range *uses {
		load, ok := ins.(*ssa.UnOp)
		if !ok || load.Op != token.MUL {
			return false
		}
	}
	return true
}

// Recognize ordinary checked index helpers from their SSA bodies. No
// particular name or parameter identifier is required.
func elementGetter(fn *ssa.Function) bool {
	if len(fn.Params) == 0 || fn.Recover != nil {
		return false
	}
	input := fn.Params[0]
	if _, ok := input.Type().Underlying().(*types.Slice); !ok {
		return false
	}
	refs := input.Referrers()
	if refs == nil {
		return false
	}
	for _, ins := range *refs {
		switch x := ins.(type) {
		case *ssa.Call:
			if !lenOrCap(x) {
				return false
			}
		case *ssa.IndexAddr:
			if !readsElement(x) {
				return false
			}
		default:
			return false
		}
	}
	getter := false
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			r, ok := ins.(*ssa.Return)
			if !ok {
				continue
			}
			if len(r.Results) != 1 {
				return false
			}
			load, ok := r.Results[0].(*ssa.UnOp)
			if !ok || load.Op != token.MUL {
				return false
			}
			addr, ok := load.X.(*ssa.IndexAddr)
			if !ok || addr.X != input {
				return false
			}
			getter = true
		}
	}
	return getter
}

// A compiler-built variadic argument array cannot be observed or
// modified through another alias. Collect every initializing store
// before its only slice view, independent of the order of the stores.
func arguments(v ssa.Value) ([]*ssa.Store, bool) {
	items, ok := v.(*ssa.Slice)
	if !ok || items.Low != nil || items.High != nil || items.Max != nil {
		return nil, false
	}
	a, ok := items.X.(*ssa.Alloc)
	if !ok {
		return nil, false
	}
	refs, view := a.Referrers(), items.Referrers()
	if refs == nil || view == nil || len(*view) != 1 {
		return nil, false
	}
	var out []*ssa.Store
	for _, ref := range *refs {
		if ref == items {
			continue
		}
		addr, ok := ref.(*ssa.IndexAddr)
		if !ok || addr.X != a {
			return nil, false
		}
		uses := addr.Referrers()
		if uses == nil || len(*uses) != 1 {
			return nil, false
		}
		store, ok := (*uses)[0].(*ssa.Store)
		if !ok || store.Addr != addr || !precedes(store, items) {
			return nil, false
		}
		out = append(out, store)
	}
	return out, true
}

func singleItem(call *ssa.Call) *ssa.Store {
	if len(call.Call.Args) != 2 {
		return nil
	}
	items, ok := call.Call.Args[1].(*ssa.Slice)
	if !ok {
		return nil
	}
	size, ok := arraySize(items.X)
	if !ok || size != 1 {
		return nil
	}
	stores, ok := arguments(items)
	if !ok || len(stores) != 1 {
		return nil
	}
	store := stores[0]
	if store == nil {
		return nil
	}
	if addr, ok := store.Addr.(*ssa.IndexAddr); ok && isInt(addr.Index, 0) {
		return store
	}
	return nil
}

func (p *project) readSlice(v ssa.Value, k field) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, ins := range *refs {
		switch x := ins.(type) {
		case *ssa.IndexAddr:
			if x.X != v || !readsElement(x) {
				return false
			}
		case *ssa.Call:
			if lenOrCap(x) {
				continue
			}
			if len(x.Call.Args) == 0 || x.Call.Args[0] != v {
				return false
			}
			if p.getters[p.localFn(x.Call.StaticCallee())] {
				continue
			}
			b, ok := x.Call.Value.(*ssa.Builtin)
			uses := x.Referrers()
			if !ok || b.Name() != "append" || uses == nil || len(*uses) != 1 {
				return false
			}
			store, ok := (*uses)[0].(*ssa.Store)
			if !ok {
				return false
			}
			addr, ok := store.Addr.(*ssa.FieldAddr)
			if !ok || sequenceField(addr) != k {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// A free API invariant for populated, unmodified compiler metadata.
// Only a direct read of the specified slice field is eligible.
func suppliedElements(k field) string {
	if k.record == nil || k.record.Obj().Pkg() == nil {
		return ""
	}
	record, ok := k.record.Underlying().(*types.Struct)
	index := k.index
	if !ok || index < 0 || index >= record.NumFields() {
		return ""
	}
	name := k.record.Obj().Pkg().Path() + "." + k.record.Obj().Name() + "." + record.Field(index).Name()
	const s = "golang.org/x/tools/go/ssa."
	switch name {
	case s + "Function.Blocks", s + "Function.Params", s + "Function.FreeVars", s + "Function.AnonFuncs",
		s + "BasicBlock.Succs", s + "BasicBlock.Preds", s + "BasicBlock.Instrs",
		s + "CallCommon.Args", s + "MakeClosure.Bindings", s + "Phi.Edges",
		"go/ast.File.Comments", "go/ast.CommentGroup.List", "go/ast.File.Decls", "go/ast.GenDecl.Specs",
		"go/ast.FieldList.List", "go/ast.BlockStmt.List", "golang.org/x/tools/go/packages.Package.Syntax":
		return name + " contains populated nodes"
	}
	return ""
}

func newSequences() *sequences {
	return &sequences{
		getters: map[*ssa.Function]bool{}, sequence: map[field]slot{},
		importedElements: map[field]string{}, elements: map[*ssa.Store]slot{},
	}
}

func (p *project) findSlices() {
	for _, fn := range p.order {
		p.getters[fn] = elementGetter(fn)
	}
	addresses := map[field][]*ssa.FieldAddr{}
	exposed := map[*types.Named]bool{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case *ssa.FieldAddr:
					k := sequenceField(x)
					if k.record == nil {
						continue
					}
					ptr, ok := x.Type().(*types.Pointer)
					if !ok {
						continue
					}
					if s, ok := ptr.Elem().Underlying().(*types.Slice); ok && nullable(s.Elem()) {
						addresses[k] = append(addresses[k], x)
					}
				case *ssa.Store:
					exposed[p.record(x.Addr.Type())] = true
				case *ssa.ChangeType:
					exposed[p.record(x.Type())] = true
					exposed[p.record(x.X.Type())] = true
				case *ssa.UnOp:
					if x.Op == token.MUL {
						// A copy could transfer a mutable slice header.
						exposed[p.record(x.X.Type())] = true
					}
				}
			}
		}
	}
	for k, addrs := range addresses {
		if !exposed[k.record] && !p.fabricated[k.record] && !p.written[k] {
			p.checkSlice(k, addrs)
		}
	}
}

func (p *project) checkSlice(k field, addrs []*ssa.FieldAddr) {
	if k.record == nil || len(addrs) == 0 {
		return
	}
	first := addrs[0]
	if first == nil {
		return
	}
	name := suppliedElements(k)
	if name == "" && !p.local[k.record.Obj().Pkg()] {
		return
	}
	var additions []*ssa.Store
	for _, a := range addrs {
		if a == nil {
			return
		}
		refs := a.Referrers()
		if refs == nil {
			return
		}
		for _, use := range *refs {
			switch x := use.(type) {
			case *ssa.UnOp:
				if x.Op != token.MUL || !p.readSlice(x, k) {
					return
				}
			case *ssa.Store:
				if name != "" || x.Addr != a {
					return
				}
				c, ok := x.Val.(*ssa.Call)
				if !ok || len(c.Call.Args) != 2 || loadedField(c.Call.Args[0]) != k {
					return
				}
				b, ok := c.Call.Value.(*ssa.Builtin)
				if !ok || b.Name() != "append" {
					return
				}
				item := singleItem(c)
				if item == nil {
					return
				}
				additions = append(additions, item)
			default:
				return
			}
		}
	}
	if name != "" {
		p.importedElements[k] = name
	} else if len(additions) > 0 {
		key := slot{member, first, k.index}
		p.sequence[k] = key
		for _, s := range additions {
			p.elements[s] = key
		}
	}
}

func (f *function) element(dst, source ssa.Value) {
	k := loadedField(source)
	if key, ok := f.sequence[k]; ok {
		f.origin(dst, key)
	} else if name := f.importedElements[k]; name != "" {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(name)})
		r := f.reg(dst, value)
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.Different, X: r, Y: zero})
	}
}
