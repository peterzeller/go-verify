package ir

import (
	"go/token"
	"go/types"
	"slices"
	"sync"
)

// An Inductive is a mathematical type that a contract file declares. Each of
// its values is built by one constructor. The type is a *types.Named, so that
// go/types compares and instantiates it. Its underlying type is a struct with
// one reserved field: a function type whose parameters are the constructors.
type Inductive struct {
	Name         string
	Args         []types.Type
	Constructors []Constructor
	// File is nil for a type of a shipped contract.
	File *DefinitionFile
}

type Constructor struct {
	Name   string
	Fields []*types.Var
}

const inductiveField = "$inductive"

// inductives maps the name of each declared type to its *DefinitionFile, which
// go/types has no place for.
var inductives sync.Map

// NewInductive declares a type. It can stand in the fields of its own
// constructors, which SetConstructors adds.
func NewInductive(name string, params []*types.TypeParam, file *DefinitionFile) *types.Named {
	obj := types.NewTypeName(token.NoPos, nil, name, nil)
	inductives.Store(obj, file)
	named := types.NewNamed(obj, nil, nil)
	named.SetTypeParams(params)
	return named
}

func SetConstructors(named *types.Named, list []Constructor) {
	var vars []*types.Var
	for _, c := range list {
		vars = append(vars, types.NewParam(token.NoPos, nil, c.Name, types.NewStruct(c.Fields, nil)))
	}
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), nil, false)
	named.SetUnderlying(types.NewStruct([]*types.Var{types.NewField(token.NoPos, nil, inductiveField, sig, false)}, nil))
}

func IsInductive(t types.Type) bool {
	named, ok := t.(*types.Named)
	if ok {
		_, ok = inductives.Load(named.Origin().Obj())
	}
	return ok
}

// InductiveOf describes an instance of a declared type.
func InductiveOf(t types.Type) (Inductive, bool) {
	if !IsInductive(t) {
		return Inductive{}, false
	}
	named := t.(*types.Named)
	file, _ := inductives.Load(named.Origin().Obj())
	in := Inductive{Name: named.Obj().Name(), File: file.(*DefinitionFile)}
	in.Args = slices.AppendSeq(in.Args, named.TypeArgs().Types())
	sig := named.Underlying().(*types.Struct).Field(0).Type().(*types.Signature)
	for c := range sig.Params().Variables() {
		in.Constructors = append(in.Constructors, Constructor{c.Name(), slices.Collect(c.Type().(*types.Struct).Fields())})
	}
	return in, true
}

// Index finds the field with this name.
func (c Constructor) Index(name string) int {
	return slices.IndexFunc(c.Fields, func(f *types.Var) bool { return f.Name() == name })
}

// Recursive reports whether a value of t can contain others of the same type.
func (in Inductive) Recursive(t types.Type) bool {
	return slices.ContainsFunc(in.Constructors, func(c Constructor) bool { return c.Recursive(t) })
}

// Recursive reports whether the constructor of t takes a value of t.
func (c Constructor) Recursive(t types.Type) bool {
	return slices.ContainsFunc(c.Fields, func(f *types.Var) bool { return types.Identical(f.Type(), t) })
}

// A Parameter is the type parameter of a definition. Definitions are
// elaborated with it as an opaque type, on which Go allows == only if it is
// comparable.
type Parameter struct {
	Name       string
	Comparable bool
}

func NewParameter(p Parameter) types.Type {
	field := types.NewField(token.NoPos, nil, "$opaque", types.NewSignatureType(nil, nil, nil, nil, nil, false), false)
	if p.Comparable {
		field = types.NewField(token.NoPos, nil, "$comparable", types.Typ[types.Bool], false)
	}
	return types.NewNamed(types.NewTypeName(token.NoPos, nil, p.Name, nil), types.NewStruct([]*types.Var{field}, nil), nil)
}

// ParameterOf also accepts a parameter of an Inductive that is being declared.
func ParameterOf(t types.Type) (Parameter, bool) {
	switch t := t.(type) {
	case *types.TypeParam:
		return Parameter{t.Obj().Name(), t.Constraint().Underlying().(*types.Interface).IsComparable()}, true
	case *types.Named:
		if IsInductive(t) {
			return Parameter{}, false
		}
		if st, ok := t.Underlying().(*types.Struct); ok && st.NumFields() == 1 {
			switch st.Field(0).Name() {
			case "$opaque", "$comparable":
				return Parameter{t.Obj().Name(), st.Field(0).Name() == "$comparable"}, true
			}
		}
	}
	return Parameter{}, false
}

type (
	// Construct builds a value with the constructor of this number.
	Construct struct {
		Constructor int
		Args        []Value
	}
	// BuiltBy tests which constructor built X.
	BuiltBy struct {
		Constructor int
		X           Value
	}
	// Component is the field Name of X. It has a value only if the constructor
	// of X has this field.
	Component struct {
		X    Value
		Name string
	}
	// Match selects the case for the constructor of X, and binds its fields.
	Match struct {
		X     Value
		Cases []Case // one for each constructor
	}
	Case struct {
		Vars []BoundVar
		Body Value
	}
)

func (Construct) valueNode() {}
func (BuiltBy) valueNode()   {}
func (Component) valueNode() {}
func (Match) valueNode()     {}
