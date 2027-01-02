package main

import (
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func (s *source) matches(sf *specFile, r *typeRef, t types.Type) bool {
	guard.Depth()
	if r == nil {
		return false
	}
	if r.name != "" {
		obj := sf.lookupType(s.pkg, r)
		typ, ok := obj.(*types.TypeName)
		return ok && types.Identical(typ.Type(), t)
	}
	elem := func(t types.Type) bool { return s.matches(sf, r.elem, t) }
	switch u := types.Unalias(t).(type) {
	case *types.Pointer:
		return r.kind == pointerRef && elem(u.Elem())
	case *types.Map:
		return r.kind == mapRef && s.matches(sf, r.key, u.Key()) && elem(u.Elem())
	case *types.Slice:
		return r.kind == sliceRef && elem(u.Elem())
	case *types.Array:
		n, ok := s.arrayLength(r)
		return r.kind == arrayRef && ok && n == u.Len() && elem(u.Elem())
	case *types.Chan:
		return r.kind == chanRef && r.dir == u.Dir() && elem(u.Elem())
	case *types.Interface:
		return r.kind == interfaceRef && u.Empty()
	case *types.Struct:
		return r.kind == structRef && u.NumFields() == 0
	case *types.Signature:
		if r.kind != functionRef || u.Variadic() || len(r.params) != u.Params().Len() || len(r.results) != u.Results().Len() {
			return false
		}
		for i, p := range r.params {
			if !s.matches(sf, p, u.Params().At(i).Type()) {
				return false
			}
		}
		for i, p := range r.results {
			if !s.matches(sf, p, u.Results().At(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// arrayLength evaluates a literal or a constant of the package.
func (s *source) arrayLength(r *typeRef) (int64, bool) {
	val := constant.MakeFromLiteral(r.length, token.INT, 0)
	if c, ok := s.pkg.Scope().Lookup(r.length).(*types.Const); ok {
		val = constant.ToInt(c.Val())
	}
	if val.Kind() != constant.Int {
		return 0, false
	}
	n, ok := constant.Int64Val(val)
	return n, ok && n >= 0
}

func basicInfo(t types.Type) types.BasicInfo {
	if b, ok := guard.Underlying(t).(*types.Basic); ok {
		return b.Info()
	}
	return 0
}

func scalar(t types.Type) bool {
	return basicInfo(t)&(types.IsBoolean|types.IsNumeric|types.IsString) != 0
}

func isMap(t types.Type) bool {
	_, ok := underlying(t).(*types.Map)
	return ok
}

func isArray(t types.Type) bool {
	_, ok := underlying(t).(*types.Array)
	return ok
}

// arrayPointer returns the array type that t points to.
func arrayPointer(t types.Type) (types.Type, bool) {
	if ptr, ok := underlying(t).(*types.Pointer); ok && isArray(ptr.Elem()) {
		return ptr.Elem(), true
	}
	return nil, false
}

// checkDataType rejects a type whose values have no model. A value holds
// its fields and array elements itself. A pointer is only an address, so its
// target is checked where the program reads or writes it.
func checkDataType(t types.Type, pos token.Position) {
	checkType(t, pos, map[types.Type]bool{})
}

func checkType(t types.Type, pos token.Position, seen map[types.Type]bool) {
	guard.Depth()
	if ir.IsWaitGroup(t) {
		fail(unsupported, pos, "a sync.WaitGroup in a field, a slice or another value. Use a local variable: var wg sync.WaitGroup")
	}
	u := guard.Underlying(t)
	if seen[u] {
		return
	}
	seen[u] = true
	if ir.IsHandle(t) || ir.IsDynamic(t) || ir.IsError(t) {
		if _, param := types.Unalias(t).(*types.TypeParam); !param {
			return
		}
	}
	switch u := u.(type) {
	case *types.Basic:
		if scalar(t) {
			return
		}
	case *types.Struct:
		for f := range u.Fields() {
			checkType(f.Type(), pos, seen)
		}
		return
	case *types.Pointer:
		return
	case *types.Slice:
		checkType(u.Elem(), pos, seen)
		return
	case *types.Array:
		checkType(u.Elem(), pos, seen)
		return
	case *types.Map:
		if !identified(u.Key()) {
			fail(unsupported, pos, "map keys of type %s in %s", u.Key(), t)
		}
		checkType(u.Key(), pos, seen)
		checkType(u.Elem(), pos, seen)
		return
	}
	fail(unsupported, pos, "unsupported value type %s", t)
}

// hasEquality reports whether the model decides == for values of a type. An
// interface can hold values that Go refuses to compare, blank fields don't
// count, and pointers to distinct zero-size variables may be equal.
func hasEquality(t types.Type) bool {
	guard.Depth()
	if ir.IsError(t) || ir.IsSync(t) {
		return false
	}
	if ir.IsInductive(t) {
		return identified(t)
	}
	switch u := guard.Underlying(t).(type) {
	case *types.Basic:
		return scalar(t) || u.Kind() == types.UnsafePointer
	case *types.Chan:
		return true
	case *types.Pointer:
		return !zeroSize(u.Elem())
	case *types.Array:
		return hasEquality(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() == "_" || !hasEquality(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func zeroSize(t types.Type) bool {
	guard.Depth()
	if ir.IsSync(t) {
		return false
	}
	switch u := guard.Underlying(t).(type) {
	case *types.Array:
		return u.Len() == 0 || zeroSize(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if !zeroSize(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// typeTag names the dynamic type of an interface value. Two types have the
// same tag only if they are identical, so a type that is local to a function,
// generic or written as a literal with fields or parameters has no tag.
func typeTag(t types.Type) (string, bool) {
	guard.Depth()
	nested := func(prefix string, elem types.Type) (string, bool) {
		tag, ok := typeTag(elem)
		return prefix + tag, ok
	}
	switch t := types.Unalias(t).(type) {
	case *types.Basic:
		return guard.Predeclared(t.Kind()).Name(), true // byte is uint8
	case *types.Named:
		obj := t.Obj()
		pkg := obj.Pkg()
		if pkg == nil {
			return obj.Name(), true
		}
		if key, ok := strings.CutPrefix(obj.Name(), ir.ClosurePrefix); ok {
			return ir.ClosurePrefix + pkg.Path() + "." + key, true
		}
		return pkg.Path() + "." + obj.Name(), obj.Parent() == pkg.Scope() && t.TypeArgs().Len() == 0
	case *types.Pointer:
		return nested("*", t.Elem())
	case *types.Slice:
		return nested("[]", t.Elem())
	case *types.Array:
		return nested("["+strconv.FormatInt(t.Len(), 10)+"]", t.Elem())
	case *types.Map:
		key, ok := nested("map[", t.Key())
		elem, known := nested("]", t.Elem())
		return key + elem, ok && known
	}
	return "", false
}
