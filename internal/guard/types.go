package guard

import "go/types"

// Underlying requires a Go value type. Some logical and tuple nodes
// deliberately have no Go type and must be handled separately.
func Underlying(t types.Type) types.Type {
	if t == nil {
		Reject("missing Go type")
	}
	return t.Underlying()
}

func Predeclared(kind types.BasicKind) *types.Basic {
	return Ptr(At(types.Typ, int(kind)))
}

func Basic(t types.Type) *types.Basic {
	return Expect[types.Basic](Underlying(t))
}

func Field(t types.Type, i int) *types.Var {
	record := Expect[types.Struct](Underlying(t))
	if i < 0 || i >= record.NumFields() {
		Reject("field %d outside struct with %d fields", i, record.NumFields())
	}
	return record.Field(i)
}

// Var checks a parameter or result position. A nil tuple has length zero.
func Var(tuple *types.Tuple, i int) *types.Var {
	if i < 0 || i >= tuple.Len() {
		Reject("position %d outside tuple of length %d", i, tuple.Len())
	}
	return tuple.At(i)
}
