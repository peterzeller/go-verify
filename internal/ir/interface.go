package ir

import (
	"go/types"
	"slices"
)

// An InterfaceContract says how the methods of an interface behave, in terms
// of functions that each implementing type defines for itself. A program
// takes the contracts that it uses as parameters, so its proof covers every
// implementation.
type InterfaceContract struct {
	Name    string
	Type    types.Type // the interface
	Extends []*InterfaceContract
	// Owns is set if the functions read the memory of the value.
	Owns      bool
	Functions []AbstractFunction
	Closed    []Fact // about the functions that return a value of the same type
	File      *InterfaceFile
	place     int // see Arrange
}

// Subject is what the functions of a contract are about: an interface value,
// or the state of its memory.
func (c *InterfaceContract) Subject() types.Type {
	if c.Owns {
		return State()
	}
	return c.Type
}

// Bases lists the contracts that c extends, each after its own bases.
func (c *InterfaceContract) Bases() []*InterfaceContract {
	var out []*InterfaceContract
	seen := map[*InterfaceContract]bool{}
	var visit func(*InterfaceContract)
	visit = func(c *InterfaceContract) {
		for _, d := range c.Extends {
			if !seen[d] {
				seen[d] = true
				visit(d)
				out = append(out, d)
			}
		}
	}
	visit(c)
	return out
}

// An AbstractFunction is declared by a contract and defined by each
// implementation. Params doesn't list the value itself.
type AbstractFunction struct {
	Name   string
	Params []types.Type
	Result types.Type
}

// A Fact is a formula that callers can rely on.
type Fact struct {
	Name    string
	Formula Value
}

// An Implementation defines the functions of a contract for one dynamic type.
type Implementation struct {
	File     *InterfaceFile
	Contract *InterfaceContract
	Label    string // of the contract, for names in antt
	Name     string // of the type
	Type     types.Type
	Tag      string
	Self     BoundVar // the value that Condition is about
	// Condition holds for the values that satisfy the contract.
	Condition Value
	// Functions are parallel to those of the contract. The first parameter is
	// the value.
	Functions []*Definition
	Memory    *Memory
}

// Memory is what belongs to a value of a type that is stored in an interface.
type Memory struct {
	File *InterfaceFile
	Name string
	Type types.Type
	Tag  string
	// Body is a tree of Own, Part and Let that ends in a Zero.
	Self BoundVar
	Body Value
}

// An InterfaceFile holds the interface contracts of a package with their
// implementations. They become one antt module.
type InterfaceFile struct {
	Module    string
	Package   string          // its name
	Path      string          // its import path
	Below     map[string]bool // the paths of the packages that it imports, directly or not
	Contracts []*InterfaceContract
	Memories  []*Memory
	Blocks    []*Implementation
}

// State is the type of what an interface value finds in its memory.
func State() types.Type { return reserved("state", types.Typ[types.Bool]) }

func IsState(t types.Type) bool {
	st, ok := t.(*types.Struct)
	return ok && st.NumFields() == 1 && st.Field(0).Name() == "$state"
}

type (
	// Satisfies states that X satisfies a contract. X is a Subject of it.
	Satisfies struct {
		Contract *InterfaceContract
		X        Value
	}
	// Abstract applies a function of a contract to X.
	Abstract struct {
		Contract *InterfaceContract
		Function int
		X        Value
		Args     []Value
	}
	// SameType compares the dynamic types of two interface values.
	SameType struct{ X, Y Value }
	// Holding states that the interface value X holds a value of a type.
	Holding struct {
		Tag  string
		Type types.Type
		X    Value
	}
	// Payload is the value in X, if X is Holding one of this type.
	Payload struct{ X Value }
)

func (Satisfies) valueNode() {}
func (Abstract) valueNode()  {}
func (SameType) valueNode()  {}
func (Holding) valueNode()   {}
func (Payload) valueNode()   {}

// InterfaceUse lists what a program takes from the interface contracts of its
// package and of others.
type InterfaceUse struct {
	File      *InterfaceFile       // of its package, or nil
	Contracts []*InterfaceContract // each after the ones that it extends
	Blocks    []*Implementation    // for types that the program can tell apart
	Memories  []*Memory
	Objects   bool // the program speaks of the memory of an interface value
}

// A finder collects the contracts and dynamic types that formulas mention.
type finder struct {
	contracts []*InterfaceContract
	tags      map[string]bool
	seen      map[*Definition]bool
	objects   bool
}

func newFinder() *finder { return &finder{tags: map[string]bool{}, seen: map[*Definition]bool{}} }

func (f *finder) add(c *InterfaceContract) {
	for _, d := range append(c.Bases(), c) {
		if !slices.Contains(f.contracts, d) {
			f.contracts = append(f.contracts, d)
		}
	}
	f.objects = f.objects || c.Owns
}

func (f *finder) value(v Value) {
	if v.Type != nil && IsState(v.Type) {
		f.objects = true
	}
	switch x := v.Node.(type) {
	case Satisfies:
		f.add(x.Contract)
	case Abstract:
		f.add(x.Contract)
	case Box:
		f.tags[x.Tag] = true
	case HasType:
		f.tags[x.Tag] = true
	case Unbox:
		f.tags[x.Tag] = true
	case UnboxOr:
		f.tags[x.Tag] = true
	case Holding:
		f.tags[x.Tag] = true
	case FunctionOf:
		if !f.seen[x.Def] {
			f.seen[x.Def] = true
			f.value(x.Def.Body)
		}
	}
	for _, x := range Operands(v) {
		f.value(x)
	}
}

func (f *finder) command(c Cmd) {
	values, inside := Parts(c)
	for _, v := range values {
		f.value(v)
	}
	for _, c := range inside {
		f.command(c)
	}
}

func (f *finder) block(b *Implementation) {
	f.add(b.Contract)
	f.value(b.Condition)
	for _, d := range b.Functions {
		f.value(d.Body)
	}
}

// Contracts lists the contracts that a block mentions, starting with its own.
func (b *Implementation) Contracts() []*InterfaceContract {
	f := newFinder()
	f.block(b)
	return f.contracts
}

// UsesObjects reports whether a block speaks of memory.
func (b *Implementation) UsesObjects() bool {
	f := newFinder()
	f.block(b)
	return f.objects
}

// Uses finds the contracts that a program speaks about. A type counts if the
// program puts it into an interface value or takes it out. The function files
// lists the files that can have blocks for the types with the given tags.
func Uses(p *Program, own *InterfaceFile, files func(tags map[string]bool) []*InterfaceFile) *InterfaceUse {
	u := &InterfaceUse{File: own}
	found := newFinder()
	for _, c := range append([]*Contract{p.Contract}, p.Helpers...) {
		found.value(c.Borrows)
		found.value(c.Pre)
		found.value(c.Post)
	}
	found.command(p.Body)
	if len(found.contracts) == 0 && !found.objects {
		return nil
	}
	mentioned := found.tags
	known := files(mentioned)
	found.tags = map[string]bool{} // the types that a block mentions stay hidden
	for more := true; more; {
		more = false
		for _, f := range known {
			for _, b := range f.Blocks {
				if mentioned[b.Tag] && slices.Contains(found.contracts, b.Contract) && !slices.Contains(u.Blocks, b) {
					u.Blocks = append(u.Blocks, b)
					found.block(b)
					more = true
				}
			}
		}
	}
	for _, f := range known {
		for _, m := range f.Memories {
			if slices.ContainsFunc(u.Blocks, func(b *Implementation) bool { return b.Memory == m }) {
				u.Memories = append(u.Memories, m)
			}
		}
	}
	u.Contracts, u.Objects = found.contracts, found.objects
	return u
}

// UsesInterfaces reports whether a formula speaks of an interface contract.
func UsesInterfaces(v Value) bool {
	return Contains(v, func(v Value) bool {
		switch x := v.Node.(type) {
		case Satisfies, Abstract, SameType, Holding, Payload:
			return true
		case FunctionOf:
			return x.Def.Inline
		}
		return v.Type != nil && IsState(v.Type)
	})
}
