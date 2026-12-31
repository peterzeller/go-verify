package antt

import (
	"fmt"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// An interface contract becomes a record: a predicate `is`, functions that
// nothing is known about, and that a function that returns Self returns a value
// of the contract. Another record for each implement
// block relates them to the definitions of the block. A program that uses
// contracts takes these records as parameters of its module, and so does its
// proof. It can then rely on nothing else.

// InterfaceModule names the module with the contracts of a package.
func InterfaceModule(f *ir.InterfaceFile) string {
	return strings.NewReplacer("Generated.", "", ".", "_").Replace(guard.Ptr(f).Module)
}

// given are the records that a module takes as parameters.
type given struct {
	contracts map[*ir.InterfaceContract]string
	params    []field // in order
	use       *ir.InterfaceUse
	aliases   aliases
}

// aliases are the names of the modules with interface contracts. That of the
// package itself is N. Within the module that is being printed, the name is
// empty.
type aliases []moduleAlias

type moduleAlias struct {
	file *ir.InterfaceFile
	name string
}

func (a *aliases) add(f *ir.InterfaceFile, own bool) {
	if slices.ContainsFunc(*a, func(x moduleAlias) bool { return x.file == f }) {
		return
	}
	name := "N"
	if !own {
		name += "_" + f.Package
		for i := 2; slices.ContainsFunc(*a, func(x moduleAlias) bool { return x.name == name }); i++ {
			name = fmt.Sprintf("N_%s_%d", f.Package, i)
		}
	}
	*a = append(*a, moduleAlias{f, name})
}

// record names a record in the module of f.
func (a aliases) record(f *ir.InterfaceFile, name string) string {
	i := slices.IndexFunc(a, func(x moduleAlias) bool { return x.file == f })
	if x := guard.At(a, i); x.name != "" {
		return x.name + "." + name
	}
	return name
}

// importing lists the modules.
func (a aliases) importing() string {
	out := ""
	for _, x := range a {
		if x.name != "" {
			out += "use goverify.Generated." + InterfaceModule(x.file) + " as " + x.name + "\n"
		}
	}
	return out
}

// The names that generated modules use for themselves.
var generatedName = regexp.MustCompile(`^([a-z][0-9]*'*|spec|vars|scope|body|deps|program|limit|now|entry|args|final|result|before|heap|later|old|new|rest|out|obj[0-9]*|items[0-9]*|last[0-9]*|longer[0-9]*|(helper|loop|swap)[0-9]+.*|objects|conditions)$`)

func lowerFirst(name string) string {
	r, n := utf8.DecodeRuneInString(name)
	return string(unicode.ToLower(r)) + name[n:]
}

func blockName(b *ir.Implementation) string { return b.Name + "_" + b.Label }

// baseField names the field that says that base i follows from c.
func baseField(c *ir.InterfaceContract, i int) string {
	name := "is-" + lowerFirst(c.Extends[i].Name)
	for _, d := range c.Extends[:i] {
		if d.Name == c.Extends[i].Name {
			name += "'"
		}
	}
	return name
}

// contractRecord names the record of a contract. Modules with short names are
// in scope next to it.
func contractRecord(c *ir.InterfaceContract) string {
	taken := reserved[c.Name]
	for _, x := range imports {
		taken = taken || slices.Contains(strings.Fields(x.names), c.Name)
	}
	if taken {
		return c.Name + "'"
	}
	return c.Name
}

// memoryRecord names the record for the memory of a type. The pointer to a
// type can have other memory than the type itself.
func memoryRecord(m *ir.Memory) string {
	if ir.IsPointer(m.Type) {
		return m.Name + "_memory"
	}
	return m.Name + "_value_memory"
}

// functionField names a function of a contract in the records about it.
func functionField(name string) string {
	switch name {
	case "is", "has", "own":
		return name + "'"
	}
	return fieldName(name)
}

// givenFor makes the parameters for a program. No field of the records in its
// module can have the same name.
func givenFor(p *ir.Program) *given {
	var names []string
	for _, v := range p.Vars {
		names = append(names, fieldName(v.Name))
	}
	for _, c := range append(slices.Clone(p.Helpers), p.Contract) {
		if c == nil || c.Signature == nil {
			continue
		}
		for v := range c.Signature.Params().Variables() {
			names = append(names, fieldName(v.Name()))
		}
	}
	use := p.Interfaces
	if use == nil {
		return nil
	}
	var a aliases
	if use.File != nil && (slices.ContainsFunc(use.Contracts, func(c *ir.InterfaceContract) bool { return c.File == use.File }) || slices.ContainsFunc(use.Blocks, func(b *ir.Implementation) bool { return b.File == use.File })) {
		a.add(use.File, true)
	}
	for _, c := range use.Contracts {
		a.add(c.File, false)
	}
	for _, b := range use.Blocks {
		a.add(b.File, false)
	}
	return newGiven(use, a, names...)
}

func newGiven(use *ir.InterfaceUse, a aliases, others ...string) *given {
	g := &given{contracts: map[*ir.InterfaceContract]string{}, use: use, aliases: a}
	taken := map[string]bool{}
	for _, name := range others {
		taken[name] = true
	}
	for _, c := range use.Contracts {
		for _, f := range c.Functions {
			taken[functionField(f.Name)] = true // a field of the records about the contract
		}
	}
	add := func(name string, typ term) string {
		name = lowerFirst(name)
		if generatedName.MatchString(name) && name != "objects" {
			name = "the_" + name
		}
		for taken[name] || reserved[name] {
			name += "'"
		}
		taken[name] = true
		g.params = append(g.params, field{name, typ})
		return name
	}
	if use.Objects {
		add("objects", atom("J.Objects"))
	}
	for _, c := range use.Contracts {
		g.contracts[c] = add(c.Name, atom(a.record(c.File, contractRecord(c))+g.arguments(c)))
	}
	for _, m := range use.Memories {
		add(memoryRecord(m), atom(a.record(m.File, memoryRecord(m))+" objects"))
	}
	for _, b := range use.Blocks {
		add(blockName(b), g.block(b))
	}
	return g
}

// arguments lists what the record of a contract takes as parameters.
func (g *given) arguments(c *ir.InterfaceContract) string {
	out := ""
	if c.Owns {
		out += " objects"
	}
	for _, d := range c.Bases() {
		out += " " + g.contracts[d]
	}
	return out
}

// block is the type of the record for an implement block.
func (g *given) block(b *ir.Implementation) term {
	out := g.aliases.record(b.File, blockName(b))
	if b.UsesObjects() {
		out += " objects"
	}
	for _, c := range b.Contracts() {
		out += " " + g.contracts[c]
	}
	return atom(out)
}

func (g *given) binders() string {
	out := ""
	for _, p := range g.params {
		out += " (" + p.name + " : " + p.typ.head + ")"
	}
	return out
}

func (g *given) names() string {
	out := ""
	for _, p := range g.params {
		out += " " + p.name
	}
	return out
}

// importing lists the modules with the records.
func (g *given) importing() string {
	out := g.aliases.importing()
	if g.use.Objects {
		out += "use goverify.GV.Objects as J\n"
	}
	return out
}

// section starts a module that takes the records as parameters.
func (g *given) section(key string) string {
	line := "mod " + key + g.binders() + " where"
	if len(line) <= 100 {
		return line + "\n"
	}
	out := "mod " + key
	for _, p := range g.params {
		out += "\n    (" + p.name + " : " + p.typ.head + ")"
	}
	return out + "\n    where\n"
}

// contractField names a function, fact or predicate of a contract. In the
// record of the contract itself it is another field.
func (d *definitions) contractField(c *ir.InterfaceContract, name string) string {
	if d.contract == c {
		return name
	}
	if d.given == nil || d.given.contracts[c] == "" {
		guard.Reject("the contract %s is no parameter of this module", c.Name)
	}
	return d.given.contracts[c] + "." + name
}

func (p printer) satisfies(x ir.Satisfies) term {
	return p.need(p.value(x.X), func(a term) term { return that(app(p.defs.contractField(x.Contract, "is"), a)) })
}

func (p printer) abstract(x ir.Abstract) term {
	name := p.defs.contractField(x.Contract, functionField(x.Contract.Functions[x.Function].Name))
	return p.values(append([]ir.Value{x.X}, x.Args...), func(args []term) term { return app(name, args...) })
}

func (p printer) holding(x ir.Holding) term {
	return p.need(p.value(x.X), func(a term) term {
		return that(app("I.Holds", p.defs.encoding(x.Type), p.defs.tag(x.Tag), a))
	})
}

// Interfaces prints the module with the contracts of a package and their
// implementations. It also returns the files that these use.
func Interfaces(f *ir.InterfaceFile) (string, []*ir.DefinitionFile, []*ir.InterfaceFile) {
	var b strings.Builder
	defs := newDefinitions(&b)
	defs.aliases = aliases{{f, ""}}
	for _, c := range f.Contracts {
		for _, d := range c.Bases() {
			defs.aliases.add(d.File, false)
		}
	}
	for _, x := range f.Blocks {
		for _, d := range x.Contracts() {
			defs.aliases.add(d.File, false)
		}
	}
	var others []*ir.InterfaceFile
	for _, x := range defs.aliases[1:] {
		others = append(others, x.file)
	}
	for _, c := range f.Contracts {
		defs.interfaceContract(c)
	}
	for _, m := range f.Memories {
		defs.memory(m)
	}
	for _, x := range f.Blocks {
		defs.implementation(x)
	}
	text := strings.TrimSuffix(b.String(), "\n")
	return header(text) + defs.aliases.importing() + strings.TrimSuffix(defs.uses(), "\n") + "\n" + text, defs.used, others
}

func (d *definitions) subject(c *ir.InterfaceContract) term { return d.dataType(c.Subject()) }

// recordOf prints a record in Type 1 with the given parameters.
func (d *definitions) recordOf(name, binders string, fields []field) {
	fmt.Fprintf(d.out, "pub record %s%s : Type 1 where\n", name, binders)
	for _, f := range fields {
		d.out.WriteString("  pub " + f.name + " : ")
		line := flat(f.typ)
		if len(line)+len(f.name) < 90 {
			d.out.WriteString(line + "\n")
			continue
		}
		f.typ.write(d.out, 4)
		d.out.WriteByte('\n')
	}
	d.out.WriteByte('\n')
}

// scope makes the parameters for a record that mentions contracts.
func (d *definitions) scope(f *ir.InterfaceFile, contracts []*ir.InterfaceContract, objects bool) string {
	d.given = newGiven(&ir.InterfaceUse{File: f, Contracts: contracts, Objects: objects}, d.aliases)
	return d.given.binders()
}

// arrow is the type of functions from the types in params.
func arrow(result term, params ...term) term {
	head := ""
	for _, p := range params {
		head += flat(p) + " → "
	}
	return atom(head + flat(result))
}

func (d *definitions) interfaceContract(c *ir.InterfaceContract) {
	binders := d.scope(c.File, c.Bases(), c.Owns)
	d.contract = c
	defer func() { d.contract, d.given = nil, nil }()
	x := d.subject(c)
	fields := []field{{"is", arrow(atom("Type 0"), x)}}
	if c.Owns {
		fields = append(fields, field{"not-nil", atom("(heap : W.Loc → W.Val) (x : I.Iface) → is (objects.at heap x).value → I.is_nil x ≡ false")})
	} else {
		fields = append(fields, field{"not-nil", atom("(x : I.Iface) → is x → I.is_nil x ≡ false")})
	}
	for i, base := range c.Extends {
		fields = append(fields, field{baseField(c, i), atom("(x : " + flat(x) + ") → is x → " + d.given.contracts[base] + ".is x")})
	}
	for _, f := range c.Functions {
		params := []term{x}
		for _, t := range f.Params {
			params = append(params, d.dataType(t))
		}
		fields = append(fields, field{functionField(f.Name), arrow(d.dataType(f.Result), params...)})
	}
	for _, x := range c.Closed {
		fresh := 0
		fields = append(fields, field{x.Name, app("E.Says", printer{fresh: &fresh, defs: d}.fact(x.Formula))})
	}
	d.recordOf(contractRecord(c), binders, fields)
}

// implementation prints what a program knows about a type that satisfies a
// contract: the meaning of each function, and which values satisfy it.
func (d *definitions) implementation(b *ir.Implementation) {
	c := b.Contract
	// The functions of the block are printed next to the record, in a section
	// with the same parameters.
	outer, names := d.out, d.names
	d.out, d.names = &strings.Builder{}, maps.Clone(d.names)
	binders := d.scope(b.File, b.Contracts(), b.UsesObjects())
	defer func() {
		text := strings.TrimSuffix(d.out.String(), "\n")
		d.out, d.names, d.given = outer, names, nil
		if binders == "" {
			d.out.WriteString(text + "\n")
			return
		}
		d.out.WriteString("mod _" + binders + " where\n" + indented.ReplaceAllString(text, "  $0") + "\n")
	}()
	name := d.given.contracts[c]
	typ, enc, tag := d.dataType(b.Type), d.encoding(b.Type), d.tag(b.Tag)
	boxed := func(a term) term { return app("I.of", enc, tag, a) }
	fresh := 0
	p := printer{fresh: &fresh, defs: d}
	m := atom("m")
	self := "(m : " + flat(typ) + ") → "
	subject, world, readable := boxed(m), "", ""
	if c.Owns {
		subject = atom("(objects.at now.heap " + flat(subject) + ").value")
		world = "(now : W.World) → "
		readable = "T.Holds now (objects.at now.heap " + flat(boxed(m)) + ") → "
	}
	says := flat(app("E.Says", p.with(b.Self.ID, known{value: m}).fact(b.Condition)))
	is := name + ".is " + flat(subject)
	fields := []field{
		{"is", atom(world + self + readable + says + " → " + is)},
		{"has", atom(world + self + readable + is + " → " + says)},
	}
	if c.Owns {
		fields = append(fields, field{"own", atom("(heap : W.Loc → W.Val) (x : I.Iface) → " + name + ".is (objects.at heap x).value → I.has_type " + flat(tag) + " x ≡ true → I.Holds " + flat(enc) + " " + flat(tag) + " x")})
	} else {
		fields = append(fields, field{"own", atom("(x : I.Iface) → " + name + ".is x → I.has_type " + flat(tag) + " x ≡ true → I.Holds " + flat(enc) + " " + flat(tag) + " x")})
	}
	for i, f := range c.Functions {
		def := b.Functions[i]
		params, actuals, args := "", []term{subject}, []term{m}
		for j, t := range f.Params {
			own := def.Params[j+1].Type
			a := atom(fmt.Sprintf("a%d", j+1))
			params += " (" + a.head + " : " + flat(d.dataType(own)) + ")"
			args = append(args, a)
			if !types.Identical(t, own) { // of type Self
				a = boxed(a)
			}
			actuals = append(actuals, a)
		}
		head := p.declare(def, "value_", app("E.Expr", d.dataType(def.Body.Type)), func(p printer) term { return p.value(def.Body) })
		value := app("E.eval", app(head.head, slices.Concat(head.args, args)...))
		if !types.Identical(f.Result, def.Body.Type) {
			value = boxed(value)
		}
		equation := flat(same(app(name+"."+functionField(f.Name), actuals...), value))
		fields = append(fields, field{functionField(f.Name), atom(world + "(m : " + flat(typ) + ")" + params + " → " + readable + equation)})
	}
	d.recordOf(blockName(b), "", fields)
}

var indented = regexp.MustCompile(`(?m)^.`)

// Given returns what the audit of a program needs to speak about it: the
// import of the records, their binders and their names. All are empty for a
// program without interface contracts.
func Given(p *ir.Program) (uses, params, args string) {
	g := givenFor(guard.Ptr(p))
	if g == nil {
		return "", "", ""
	}
	return g.importing(), strings.TrimSpace(g.binders()), g.names()
}

// memory prints what belongs to the values of a type. Its parts can be other
// interface values.
func (d *definitions) memory(m *ir.Memory) {
	fresh := 0
	p := printer{fresh: &fresh, defs: d}
	x := atom(p.name("m"))
	typ := flat(d.dataType(m.Type))
	steps := p.with(m.Self.ID, known{value: x}).steps(m.Body)
	name := "memory_" + strings.TrimSuffix(memoryRecord(m), "_memory")
	define(d.out, name, "(objects : J.Objects) → "+typ+" → T.Body I.Iface objects.State", lambda("objects "+x.head, steps))
	whole := "(objects.at heap " + flat(app("I.of", d.encoding(m.Type), d.tag(m.Tag), x)) + ")"
	parts := "(T.view heap (objects.at heap) (" + name + " objects " + x.head + ") (λ _. false) 0)"
	binders := "(heap : W.Loc → W.Val) (" + x.head + " : " + typ + ") → "
	d.recordOf(memoryRecord(m), " (objects : J.Objects)", []field{
		{"parts", atom(binders + whole + ".ok → J.Shape " + whole + " " + parts)},
		{"whole", atom(binders + parts + ".ok → J.Shape " + parts + " " + whole)},
	})
}

// records lists what the records say, for the search.
func (g *given) records() []string {
	if g == nil {
		return nil
	}
	var out []string
	if g.use.Objects {
		out = append(out, "objects.kept")
	}
	for _, m := range g.use.Memories {
		for _, p := range g.params {
			if p.typ.head == g.aliases.record(m.File, memoryRecord(m))+" objects" {
				out = append(out, p.name+".parts", p.name+".whole")
			}
		}
	}
	for _, c := range g.use.Contracts {
		name := g.contracts[c]
		for i := range c.Extends {
			out = append(out, name+"."+baseField(c, i))
		}
		for _, x := range c.Closed {
			out = append(out, name+"."+x.Name)
		}
	}
	for _, p := range g.params {
		for _, b := range g.use.Blocks {
			if p.typ.head == g.block(b).head {
				out = append(out, p.name+".is", p.name+".has", p.name+".own")
				for _, f := range b.Contract.Functions {
					out = append(out, p.name+"."+functionField(f.Name))
				}
			}
		}
	}
	return out
}
