package main

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func (s *source) matches(sf *specFile, r *typeRef, t types.Type) bool {
	guard.Depth()
	if r == nil {
		return false
	}
	if r.pointer {
		pt, ok := types.Unalias(t).(*types.Pointer)
		return ok && s.matches(sf, r.elem, pt.Elem())
	}
	if r.name != "" {
		obj := sf.lookupType(s.pkg, r)
		typ, ok := obj.(*types.TypeName)
		return ok && types.Identical(typ.Type(), t)
	}
	switch u := types.Unalias(t).(type) {
	case *types.Map:
		return r.key != nil && s.matches(sf, r.key, u.Key()) && s.matches(sf, r.elem, u.Elem())
	case *types.Slice:
		return r.key == nil && s.matches(sf, r.elem, u.Elem())
	}
	return false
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

// A struct may contain shared views. Elements of a slice or map stay
// copyable, and a pointer refers to a scalar, a pointer or a
// finite record.
func checkDataType(t types.Type, pos token.Position, container bool) {
	checkType(t, pos, container, map[types.Type]bool{})
}

// checkResultType also allows an error, which a function can return and a
// local variable can hold.
func checkResultType(t types.Type, pos token.Position) {
	if !ir.IsError(t) {
		checkDataType(t, pos, true)
	}
}

func checkType(t types.Type, pos token.Position, container bool, stack map[types.Type]bool) {
	guard.Depth()
	u := guard.Underlying(t)
	if stack[u] {
		fail(unsupported, pos, "recursive data type %s", t)
	}
	switch u := u.(type) {
	case *types.Basic:
		if scalar(t) {
			return
		}
	case *types.Struct:
		stack[u] = true
		defer delete(stack, u)
		for f := range u.Fields() {
			if f.Embedded() || f.Name() == "_" {
				fail(unsupported, pos, "embedded or blank fields in %s", t)
			}
			checkType(f.Type(), pos, container, stack)
		}
		return
	case *types.Pointer:
		elem := guard.Underlying(u.Elem())
		_, record := elem.(*types.Struct)
		if container && (record || scalar(elem) || ir.IsPointer(elem)) {
			checkType(u.Elem(), pos, true, stack)
			return
		}
	case *types.Slice:
		if container {
			checkType(u.Elem(), pos, false, stack)
			return
		}
	case *types.Map:
		if container && basicInfo(u.Key())&(types.IsBoolean|types.IsInteger|types.IsString) != 0 {
			checkType(u.Elem(), pos, false, stack)
			return
		}
	}
	fail(unsupported, pos, "unsupported value type %s", t)
}

// Call only after checkDataType has established a finite shape.
func hasResource(t types.Type) bool {
	guard.Depth()
	switch u := guard.Underlying(t).(type) {
	case *types.Map, *types.Slice, *types.Pointer:
		return true
	case *types.Struct:
		for field := range u.Fields() {
			if hasResource(field.Type()) {
				return true
			}
		}
	}
	return false
}
