package ir

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Contracts add a few types to those of Go. They are encoded as structs
// with one reserved field, so that go/types compares them structurally. A
// reserved name can't occur in Go source.

// ContentsKind is a mathematical collection. A contents value needs no
// permission and doesn't change when memory does.
type ContentsKind uint8

const (
	Seq ContentsKind = iota
	Set
	Multiset
	Dict
)

var contentsNames = [...]string{"seq", "set", "multiset", "dict"}

func (k ContentsKind) String() string { return contentsNames[k] }

// ContentsKindOf finds the kind with this name.
func ContentsKindOf(name string) (ContentsKind, bool) {
	for i, n := range contentsNames {
		if n == name {
			return ContentsKind(i), true
		}
	}
	return 0, false
}

func reserved(name string, fields ...types.Type) types.Type {
	var vars []*types.Var
	for i, t := range fields {
		label := "$" + name
		if i > 0 {
			label += "Value"
		}
		vars = append(vars, types.NewField(token.NoPos, nil, label, t, false))
	}
	return types.NewStruct(vars, nil)
}

// ContentsType is seq[elem], set[elem], multiset[elem] or dict[key]elem.
// Key is only used for a dict.
func ContentsType(kind ContentsKind, key, elem types.Type) types.Type {
	if kind == Dict {
		return reserved(kind.String(), key, elem)
	}
	return reserved(kind.String(), elem)
}

// Contents describes a contents type. Range is the type of its members:
// the keys of a dict and the elements of the others. Elem is the type of
// the value at an index.
type Contents struct {
	Kind        ContentsKind
	Range, Elem types.Type
}

func ContentsOf(t types.Type) (Contents, bool) {
	st, ok := t.(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return Contents{}, false
	}
	first := st.Field(0)
	name := first.Name()
	if name[0] != '$' {
		return Contents{}, false
	}
	kind, ok := ContentsKindOf(name[1:])
	if !ok {
		return Contents{}, false
	}
	c := Contents{Kind: kind, Range: first.Type(), Elem: first.Type()}
	switch kind {
	case Dict:
		c.Elem = st.Field(1).Type()
	case Multiset:
		c.Elem = Integer()
	}
	return c, true
}

// Integer is the type of mathematical integers.
func Integer() types.Type { return reserved("integer", types.Typ[types.Bool]) }

func IsInteger(t types.Type) bool {
	st, ok := t.(*types.Struct)
	return ok && st.NumFields() == 1 && st.Field(0).Name() == "$integer"
}

// Natural is the type of integers that are not negative. An expression widens
// a value of this type at once, so all arithmetic is on Integer.
func Natural() types.Type { return reserved("natural", types.Typ[types.Bool]) }

func IsNatural(t types.Type) bool {
	st, ok := t.(*types.Struct)
	return ok && st.NumFields() == 1 && st.Field(0).Name() == "$natural"
}

// Assertion is the type of a formula that contains permissions. A bool can
// be used as an assertion, but not the other way round.
func Assertion() types.Type { return reserved("assertion", types.Typ[types.Bool]) }

func IsAssertion(t types.Type) bool {
	st, ok := t.(*types.Struct)
	return ok && st.NumFields() == 1 && st.Field(0).Name() == "$assertion"
}

// LogicalFunction is the type of a function in a contract. A Go function
// value has an ordinary *types.Signature instead, and can't be called there.
func LogicalFunction(sig *types.Signature) types.Type { return reserved("function", sig) }

func IsLogicalFunction(t types.Type) (*types.Signature, bool) {
	st, ok := t.(*types.Struct)
	if !ok || st.NumFields() != 1 || st.Field(0).Name() != "$function" {
		return nil, false
	}
	sig, ok := st.Field(0).Type().(*types.Signature)
	return sig, ok
}

// TypeString spells a contract type for diagnostics.
func TypeString(t types.Type) string {
	if t == nil {
		return "no value"
	}
	if IsInteger(t) {
		return "integer"
	}
	if IsNatural(t) {
		return "natural"
	}
	if IsAssertion(t) {
		return "assertion"
	}
	if IsState(t) {
		return "state"
	}
	if c, ok := ContentsOf(t); ok {
		if c.Kind == Dict {
			return "dict[" + TypeString(c.Range) + "]" + TypeString(c.Elem)
		}
		return c.Kind.String() + "[" + TypeString(c.Range) + "]"
	}
	if sig, ok := IsLogicalFunction(t); ok {
		t = sig
	}
	if named, ok := t.(*types.Named); ok && IsInductive(t) && named.TypeArgs().Len() > 0 {
		var args []string
		for a := range named.TypeArgs().Types() {
			args = append(args, TypeString(a))
		}
		return named.Obj().Name() + "[" + strings.Join(args, ", ") + "]"
	}
	if named, ok := t.(*types.Named); ok && strings.HasPrefix(named.Obj().Name(), ClosurePrefix) {
		return named.Obj().Name()
	}
	return types.TypeString(t, func(p *types.Package) string { return p.Name() })
}

// Old evaluates X in the memory of the function's entry.
type Old struct{ X Value }

// Bound is a variable of a quantifier, definition or function literal.
type Bound Local

// AnyFunction is a variable that ranges over all total functions.
type AnyFunction Local

// BoundVar declares a Bound or AnyFunction.
type BoundVar struct {
	ID   Local
	Type types.Type
}

// A Definition is a named contract function. Its body is closed over the
// parameters. It gets the current memory only if Reads is set.
type Definition struct {
	Name   string
	Params []BoundVar
	Body   Value
	Reads  bool
	// Shrinks is the parameter that gets smaller in each Recursion. The body
	// of a definition without a Recursion doesn't use it.
	Shrinks   int
	Recursive bool
	// Owns is set if the body claims memory. The definition then describes a
	// data structure: its value, and the memory that belongs to it. The body
	// is a tree of Choice, Own, Part and Let above the values it returns.
	Owns bool
	// Inline is set for a function of an implement block and for a definition
	// that uses an interface contract. Each program states it for itself.
	Inline bool
	// Region is set for the memory of an interface value. The body is unknown.
	Region bool
	// File is nil for a definition of a shipped contract, which each
	// program states for itself.
	File *DefinitionFile
	// Formal are the type parameters of a generic definition, as they stand in
	// Params and Body. An instance of it has these types replaced by Actual.
	Formal  []types.Type
	Generic *Definition
	Actual  []types.Type
}

// A DefinitionFile holds the definitions and types of one contract file. They
// become one antt module, which proofs about different functions share.
// Generic types stand for themselves.
type DefinitionFile struct {
	Module string
	Types  []types.Type
	Defs   []*Definition
}

type (
	// FunctionOf uses a definition as a function value.
	FunctionOf struct{ Def *Definition }
	Lambda     struct {
		Params []BoundVar
		Body   Value
	}
	// Invoke applies a FunctionOf, Lambda, Bound or AnyFunction.
	Invoke struct {
		Fn   Value
		Args []Value
	}
	// Recursion applies the definition that contains it. The argument for
	// Def.Shrinks must be smaller than the parameter.
	Recursion struct {
		Def  *Definition
		Args []Value
	}
	Choice struct{ Test, Yes, No Value }
)

type (
	// Own claims what the Permission X covers and continues with Rest. The
	// parts of X are variables or don't read memory.
	Own struct{ X, Rest Value }
	// Part claims what another structure owns and binds its value. Of is an
	// Invoke or Recursion of a definition that owns memory.
	Part struct {
		Var      BoundVar
		Of, Rest Value
	}
	// Let binds a value that is read at this point.
	Let struct {
		Var      BoundVar
		Of, Rest Value
	}
	// SizeOf counts how often the structure X claims memory. It is a measure:
	// a part is smaller than the whole.
	SizeOf struct{ X Value }
)

// OwnedCall reports whether v calls a definition that owns memory.
func OwnedCall(v Value) bool {
	switch x := v.Node.(type) {
	case Recursion:
		return x.Def.Owns
	case Invoke:
		fn, ok := x.Fn.Node.(FunctionOf)
		return ok && fn.Def.Owns
	}
	return false
}

// Permission is the right to read or write what the reference X covers: the
// object of a pointer or its Field, the elements of a slice from Low to
// High, one Element, all entries of a map, or all that an OwnedCall owns.
type Permission struct {
	Write     bool
	X         Value
	Field     *int
	Element   *Value
	Low, High *Value
}

// SameElement compares the addresses of A[I] and B[J].
type SameElement struct{ A, I, B, J Value }

// A Domain is a collection that a quantifier or membership test ranges
// over. X is a slice, string, map or contents value. Without X the domain
// is a range if Low is set, and otherwise all values of Type.
type Domain struct {
	Type types.Type // of the members
	X    *Value
	// Count limits a slice to a prefix.
	Count     *Value
	Low, High *Value
}

type Quantifier struct {
	Name   string
	Pos    token.Position
	All    bool
	Var    BoundVar
	Domain Domain
	Body   Value
}

// Member tests X against a set, multiset or dict.
type Member struct{ X, In Value }

type (
	// ContentsFrom reads the contents of a slice, string, map or seq.
	ContentsFrom struct{ X Value }
	// ContentsLit lists elements, or keys and values in turn for a dict.
	ContentsLit struct{ Elems []Value }
	// ContentsOp is +, -, &, == or <= on two values of the same type.
	ContentsOp struct {
		Op   token.Token
		X, Y Value
	}
	ContentsSize  struct{ X Value }
	ContentsAt    struct{ X, Index Value }
	ContentsSlice struct {
		X         Value
		Low, High *Value
	}
	ContentsWith struct{ X, Index, Elem Value }
	// Visited is the set of the first Count elements of the seq X.
	Visited struct{ X, Count Value }
)

type Mathematical struct{ X Value }

// ToNatural is the integer X as a natural number. It must not be negative.
type ToNatural struct{ X Value }
type MathBinary struct {
	Op   token.Token
	X, Y Value
}
type Number struct{ N constant.Value }

func (Old) valueNode()           {}
func (Bound) valueNode()         {}
func (AnyFunction) valueNode()   {}
func (FunctionOf) valueNode()    {}
func (Lambda) valueNode()        {}
func (Invoke) valueNode()        {}
func (Recursion) valueNode()     {}
func (Choice) valueNode()        {}
func (Own) valueNode()           {}
func (Part) valueNode()          {}
func (Let) valueNode()           {}
func (SizeOf) valueNode()        {}
func (SameElement) valueNode()   {}
func (Quantifier) valueNode()    {}
func (Member) valueNode()        {}
func (ContentsFrom) valueNode()  {}
func (ContentsLit) valueNode()   {}
func (ContentsOp) valueNode()    {}
func (ContentsSize) valueNode()  {}
func (ContentsAt) valueNode()    {}
func (ContentsSlice) valueNode() {}
func (ContentsWith) valueNode()  {}
func (Visited) valueNode()       {}
func (Mathematical) valueNode()  {}
func (ToNatural) valueNode()     {}
func (MathBinary) valueNode()    {}
func (Number) valueNode()        {}
func (Permission) valueNode()    {}

// Operands lists the direct subexpressions of a contract expression.
func Operands(v Value) []Value {
	opt := func(xs []Value, more ...*Value) []Value {
		for _, x := range more {
			if x != nil {
				xs = append(xs, *x)
			}
		}
		return xs
	}
	switch x := v.Node.(type) {
	case Old:
		return []Value{x.X}
	case Lambda:
		return []Value{x.Body}
	case Invoke:
		return append([]Value{x.Fn}, x.Args...)
	case Recursion:
		return x.Args
	case Choice:
		return []Value{x.Test, x.Yes, x.No}
	case Own:
		return []Value{x.X, x.Rest}
	case Part:
		return []Value{x.Of, x.Rest}
	case Let:
		return []Value{x.Of, x.Rest}
	case SizeOf:
		return []Value{x.X}
	case Permission:
		return opt([]Value{x.X}, x.Element, x.Low, x.High)
	case SameElement:
		return []Value{x.A, x.I, x.B, x.J}
	case Quantifier:
		return opt([]Value{x.Body}, x.Domain.X, x.Domain.Count, x.Domain.Low, x.Domain.High)
	case Member:
		return []Value{x.X, x.In}
	case ContentsFrom:
		return []Value{x.X}
	case ContentsLit:
		return x.Elems
	case ContentsOp:
		return []Value{x.X, x.Y}
	case ContentsSize:
		return []Value{x.X}
	case ContentsAt:
		return []Value{x.X, x.Index}
	case ContentsSlice:
		return opt([]Value{x.X}, x.Low, x.High)
	case ContentsWith:
		return []Value{x.X, x.Index, x.Elem}
	case Visited:
		return []Value{x.X, x.Count}
	case Mathematical:
		return []Value{x.X}
	case ToNatural:
		return []Value{x.X}
	case MathBinary:
		return []Value{x.X, x.Y}
	case ErrorValue:
		return opt(nil, x.Payload)
	case Unary:
		return []Value{x.X}
	case Binary:
		return []Value{x.X, x.Y}
	case Select:
		return []Value{x.X}
	case Record:
		return x.Fields
	case Access:
		return []Value{x.X, x.Index}
	case With:
		return []Value{x.X, x.Index, x.Elem}
	case Box:
		return []Value{x.X}
	case HasType:
		return []Value{x.X}
	case Unbox:
		return []Value{x.X}
	case UnboxOr:
		return []Value{x.X}
	case Satisfies:
		return []Value{x.X}
	case Abstract:
		return append([]Value{x.X}, x.Args...)
	case SameType:
		return []Value{x.X, x.Y}
	case Holding:
		return []Value{x.X}
	case Payload:
		return []Value{x.X}
	case Reslice:
		return opt([]Value{x.X, x.Low}, x.High, x.Max)
	case ApplyBuiltin:
		return x.Args
	case Deref:
		return []Value{x.Root}
	case SharedMutex:
		return x.Mutex.values()
	case FrozenField:
		return x.Mutex.values()
	case HeldMutex:
		return x.Mutex.values()
	case MayWait:
		return []Value{x.At.Root}
	case AfterTasks:
		return []Value{x.X, {Node: x.Group}}
	case Construct:
		return x.Args
	case BuiltBy:
		return []Value{x.X}
	case Component:
		return []Value{x.X}
	case Match:
		out := []Value{x.X}
		for _, c := range x.Cases {
			out = append(out, c.Body)
		}
		return out
	}
	return nil
}

// readsMemory reports whether v itself, apart from its operands, reads a
// slice element, a map or the target of a pointer.
func readsMemory(v Value) bool {
	stored := func(x Value) bool {
		if x.Type == nil {
			return false
		}
		switch x.Type.Underlying().(type) {
		case *types.Slice, *types.Map:
			return true
		}
		return false
	}
	switch x := v.Node.(type) {
	case Deref:
		return true
	case Access:
		return stored(x.X)
	case ApplyBuiltin:
		if x.Op != LengthOf && x.Op != ByteString {
			return false
		}
		_, slice := x.Args[0].Type.Underlying().(*types.Slice)
		return stored(x.Args[0]) && (x.Op == ByteString || !slice)
	case ContentsFrom:
		return stored(x.X)
	case Member:
		return stored(x.In)
	case Quantifier:
		return x.Domain.X != nil && stored(*x.Domain.X)
	case FunctionOf:
		return x.Def.Reads
	}
	return false
}

// HasPermission reports whether a formula names a permission.
func HasPermission(v Value) bool { return hasPermission(v, func(Permission) bool { return true }) }

// MayWrite reports whether a formula names a write permission.
func MayWrite(v Value) bool { return hasPermission(v, func(p Permission) bool { return p.Write }) }

func hasPermission(v Value, match func(Permission) bool) bool {
	switch x := v.Node.(type) {
	case Permission:
		if match(x) {
			return true
		}
	case FunctionOf:
		if !x.Def.Owns && hasPermission(x.Def.Body, match) {
			return true
		}
	case Old, AfterTasks:
		return false // after(...) says who will have the memory later
	}
	return slices.ContainsFunc(Operands(v), func(x Value) bool { return hasPermission(x, match) })
}

// DependsOnMemory reports whether the value of a contract expression can
// change when memory does. Reads below Old see a fixed state.
func DependsOnMemory(v Value) bool {
	if _, ok := v.Node.(Old); ok {
		return false
	}
	return Contains(v, readsMemory)
}

// Executable reports whether the comparison with Go can evaluate a
// contract expression. It expands definitions, which is impossible for a
// recursive one or one that owns memory. Mathematical types and unknown
// functions have no executable form.
func Executable(v Value) bool {
	switch v.Node.(type) {
	case Satisfies, Abstract:
		return false // unknown functions
	case SharedMutex, HeldMutex, MayWait, MayWaitAny, FrozenField, AfterTasks:
		return false // the model with one goroutine has no mutexes
	case Construct, BuiltBy, Component, Match:
		return false
	}
	if fn, ok := v.Node.(FunctionOf); ok && (fn.Def.Recursive || fn.Def.Owns || !Executable(fn.Def.Body)) {
		return false
	}
	return !slices.ContainsFunc(Operands(v), func(x Value) bool { return !Executable(x) })
}

// Contains searches a contract expression for a node.
func Contains(v Value, match func(Value) bool) bool {
	if match(v) {
		return true
	}
	for _, x := range Operands(v) {
		if _, ok := x.Node.(Old); !ok && Contains(x, match) {
			return true
		}
	}
	return false
}
