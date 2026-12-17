package main

import (
	"go/token"
	"go/types"
)

func (s *source) matches(r *typeRef, t types.Type) bool {
	if r == nil {
		return false
	}
	if r.pointer {
		pt, ok := types.Unalias(t).(*types.Pointer)
		return ok && s.matches(r.elem, pt.Elem())
	}
	if r.name != "" {
		obj := s.pkg.Scope().Lookup(r.name)
		if obj == nil {
			obj = types.Universe.Lookup(r.name)
		}
		typ, ok := obj.(*types.TypeName)
		return ok && types.Identical(typ.Type(), t)
	}
	switch u := types.Unalias(t).(type) {
	case *types.Map:
		return r.key != nil && s.matches(r.key, u.Key()) && s.matches(r.elem, u.Elem())
	case *types.Slice:
		return r.key == nil && s.matches(r.elem, u.Elem())
	}
	return false
}

func basicInfo(t types.Type) types.BasicInfo {
	if b, ok := t.Underlying().(*types.Basic); ok {
		return b.Info()
	}
	return 0
}

func scalar(t types.Type) bool {
	return basicInfo(t)&(types.IsBoolean|types.IsNumeric|types.IsString) != 0
}

// Shared containers are top-level parameters. Their elements and the fields
// of value structs must have finite, copyable representations.
func checkDataType(t types.Type, pos token.Position, container bool) {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if scalar(t) {
			return
		}
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			f := u.Field(i)
			if f.Embedded() || f.Name() == "_" {
				fail(unsupported, pos, "embedded or blank fields in %s", t)
			}
			checkDataType(f.Type(), pos, false)
		}
		return
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Struct); container && ok {
			checkDataType(u.Elem(), pos, false)
			return
		}
	case *types.Slice:
		if container {
			checkDataType(u.Elem(), pos, false)
			return
		}
	case *types.Map:
		if container && basicInfo(u.Key())&(types.IsBoolean|types.IsInteger|types.IsString) != 0 {
			checkDataType(u.Elem(), pos, false)
			return
		}
	}
	fail(unsupported, pos, "unsupported value type %s", t)
}
