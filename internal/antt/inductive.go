package antt

import (
	"fmt"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints the types that contracts declare, and type parameters. A
// type becomes a datatype of antt with the same constructors, in the module of
// its contract file. For a type tree with a constructor node and a field left,
// the module also has the functions
//
//	is'node     whether a tree is a node
//	tree'left   the field, or a given value for a constructor without it
//	match'tree  a case for each constructor
//	size'tree   how many constructors take a tree, which recursion decreases
//	eq'tree     the test for equality
//
// An identifier of a contract can't hold the prime.

// taken_ are the names that generated modules use for something else.
var taken_ = regexp.MustCompile(`^((q|x|i|a|v)[0-9]+|now|self|y|f|h|match|size|eq|is|(def|own|step|equation|body|open|close|keep|value|type|zero|eq|access|text)_.*)$`)

func importedName(name string) bool {
	return slices.ContainsFunc(imports, func(x struct{ module, names string }) bool { return slices.Contains(strings.Fields(x.names), name) })
}

func constructorName(c ir.Constructor) string {
	if reserved[c.Name] || importedName(c.Name) || taken_.MatchString(c.Name) {
		return c.Name + "'"
	}
	return c.Name
}

// typeName is that of the datatype. Types and constructors can share a name.
func typeName(in ir.Inductive) string {
	if constructorName(ir.Constructor{Name: in.Name}) != in.Name || slices.ContainsFunc(in.Constructors, func(c ir.Constructor) bool { return c.Name == in.Name }) {
		return in.Name + "''"
	}
	return in.Name
}

func parameterName(p ir.Parameter) string { return p.Name + "'" }

// dictionary is what the module that is being printed knows about a type
// parameter: its zero_ value or its eq_ test. The definition gets it as an
// argument.
func (d *definitions) dictionary(kind string, p ir.Parameter) term {
	name := kind + p.Name
	if d.needs == nil {
		guard.Reject("a type parameter outside a definition")
	}
	d.needs[name] = true
	return atom(name)
}

// telescope declares the type parameters of a definition, with what it needs
// to know about them. It returns the binders and the arguments that stand for
// them, with and without the types.
func telescope(formal []types.Type, needs map[string]bool) (binders, args, names string) {
	for _, t := range formal {
		p, _ := ir.ParameterOf(t)
		name := parameterName(p)
		binders += "{" + name + " : Type 0} "
		args += " {" + name + " = " + name + "}"
		names += " {" + name + "}"
		for _, x := range []struct{ kind, typ string }{{"zero_", ""}, {"eq_", "W.Eq "}} {
			if needs[x.kind+p.Name] {
				binders += "(" + x.kind + p.Name + " : " + x.typ + name + ") "
				args += " " + x.kind + p.Name
				names += " " + x.kind + p.Name
			}
		}
	}
	if binders != "" {
		binders += "→ "
	}
	return binders, args, names
}

// actuals gives the parameters of a generic definition their values.
func (d *definitions) actuals(formal, actual []types.Type, needs map[string]bool) []term {
	var out []term
	for i, t := range formal {
		p, _ := ir.ParameterOf(t)
		out = append(out, atom("{"+parameterName(p)+" = "+flat(d.dataType(actual[i]))+"}"))
		if needs["zero_"+p.Name] {
			out = append(out, d.zeroValue(actual[i]))
		}
		if needs["eq_"+p.Name] {
			out = append(out, d.identity(actual[i]))
		}
	}
	return out
}

// generic prints one definition with its own type parameters, and returns what
// it needs to know about them.
func (d *definitions) generic(print func()) map[string]bool {
	outer := d.needs
	d.needs = map[string]bool{}
	print()
	needs := d.needs
	d.needs = outer
	return needs
}

// hasIdentity reports whether equality of the values of a type can be tested.
func hasIdentity(t types.Type) bool {
	if c, ok := ir.ContentsOf(t); ok {
		return c.Kind == ir.Seq && hasIdentity(c.Elem)
	}
	return hasEquality(t)
}

// identity is the instance of W.Eq for a type. It also covers sequences, which
// collections compare in another way.
func (d *definitions) identity(t types.Type) term {
	if c, ok := ir.ContentsOf(t); ok && hasIdentity(t) {
		return app("K.eq_list", d.identity(c.Elem))
	}
	return d.equality(t)
}

// module is the prefix for the names of a definition file.
func (d *definitions) module(f *ir.DefinitionFile) string {
	if f == nil {
		unsupported("a type of a shipped contract")
	}
	if f == d.file {
		return ""
	}
	i := slices.Index(d.used, f)
	if i < 0 {
		i = len(d.used)
		d.used = append(d.used, f)
	}
	return "D" + strconv.Itoa(i+1) + "."
}

// inductive describes a declared type and makes its names available. All of
// them start with the prefix.
func (d *definitions) inductive(t types.Type) (in ir.Inductive, prefix string) {
	in, ok := ir.InductiveOf(t)
	if !ok {
		guard.Reject("expected a type with constructors")
	}
	prefix = d.module(in.File)
	if prefix == "" {
		for _, whole := range in.File.Types {
			if same, _ := ir.InductiveOf(whole); same.Name == in.Name {
				d.declareInductive(whole)
				return in, prefix
			}
		}
		unsupported("type %s", in.Name)
	}
	return in, prefix
}

func (d *definitions) inductiveType(t types.Type) term {
	in, prefix := d.inductive(t)
	var args []term
	for _, a := range in.Args {
		args = append(args, d.dataType(a))
	}
	return app(prefix+typeName(in), args...)
}

func (d *definitions) construct(t types.Type, constructor int, args []term) term {
	in, prefix := d.inductive(t)
	c := in.Constructors[constructor]
	return app(prefix+constructorName(c), args...)
}

// first is the first constructor that needs no other value of the type.
func first(t types.Type, in ir.Inductive) int {
	return slices.IndexFunc(in.Constructors, func(c ir.Constructor) bool { return !c.Recursive(t) })
}

func (d *definitions) zeroInductive(t types.Type) term {
	in, _ := d.inductive(t)
	i := first(t, in)
	if i < 0 {
		guard.Reject("the type %s has no values", in.Name)
	}
	var args []term
	for _, f := range in.Constructors[i].Fields {
		args = append(args, d.zeroValue(f.Type()))
	}
	return d.construct(t, i, args)
}

func (d *definitions) equalInductive(t types.Type) term {
	in, prefix := d.inductive(t)
	var args []term
	for _, a := range in.Args {
		args = append(args, d.identity(a))
	}
	return app(prefix+"eq'"+typeName(in), args...)
}

// hasFields reports whether equality identifies the fields of all constructors.
func hasFields(t types.Type, in ir.Inductive, identified func(types.Type) bool) bool {
	return !slices.ContainsFunc(in.Constructors, func(c ir.Constructor) bool {
		return slices.ContainsFunc(c.Fields, func(f *types.Var) bool { return !types.Identical(f.Type(), t) && !identified(f.Type()) })
	})
}

// component prints t.left. Only some constructors may have the field.
func (p printer) component(t types.Type, name string, x term) term {
	in, prefix := p.defs.inductive(t)
	var tests []term
	var field *types.Var
	for _, c := range in.Constructors {
		if i := c.Index(name); i >= 0 {
			field = c.Fields[i]
			tests = append(tests, app(prefix+"is'"+c.Name, x))
		}
	}
	value := app(prefix+typeName(in)+"'"+name, p.defs.zeroValue(guard.Ptr(field).Type()), x)
	if len(tests) == len(in.Constructors) {
		return pure(value)
	}
	test := tests[len(tests)-1]
	for _, more := range slices.Backward(tests[:len(tests)-1]) {
		test = app("cond", more, atom("true"), test)
	}
	return app("E.guard", same(test, atom("true")), value)
}

// match prints a switch, whose cases are values or facts.
func (p printer) match(x ir.Match, a term, body func(printer, ir.Value) term) term {
	in, prefix := p.defs.inductive(x.X.Type)
	args := []term{a}
	for _, c := range x.Cases {
		inner, names := p, []string{}
		for _, v := range c.Vars {
			name := p.name("x")
			inner, names = inner.with(v.ID, known{value: atom(name)}), append(names, name)
		}
		branch := body(inner, c.Body)
		if len(names) > 0 {
			branch = lambda(strings.Join(names, " "), branch)
		}
		args = append(args, branch)
	}
	return app(prefix+"match'"+typeName(in), args...)
}

// declareInductive prints a type with its own parameters.
func (d *definitions) declareInductive(t types.Type) {
	in, _ := ir.InductiveOf(t)
	name := typeName(in)
	if d.taken[name] {
		return
	}
	d.taken[name] = true
	params, implicit, whole := "", "", name
	equal, tests := "", ""
	for _, a := range in.Args {
		p, _ := ir.ParameterOf(a)
		q := parameterName(p)
		params += " (" + q + " : Type 0)"
		implicit += "{" + q + " : Type 0} "
		whole += " " + q
		equal += "(eq_" + p.Name + " : W.Eq " + q + ") "
		tests += " eq_" + p.Name
	}
	arrow := func(binders string) string {
		if binders == "" {
			return ""
		}
		return binders + "→ "
	}
	arg := whole
	if len(in.Args) > 0 {
		arg = "(" + whole + ")"
	}
	// The types of the fields come first, since they can declare others.
	fields := make([][]string, len(in.Constructors))
	for i, c := range in.Constructors {
		for _, f := range c.Fields {
			typ := arg
			if !types.Identical(f.Type(), t) {
				typ = flat(d.dataType(f.Type()))
			}
			fields[i] = append(fields[i], typ)
		}
	}
	var b strings.Builder
	pattern := func(c ir.Constructor, vars func(i int) string) string {
		out := constructorName(c)
		for i := range c.Fields {
			out += " " + vars(i)
		}
		if len(c.Fields) > 0 {
			return "(" + out + ")"
		}
		return out
	}
	blank := func(int) string { return "_" }
	numbered := func(prefix string) func(int) string {
		return func(i int) string { return prefix + strconv.Itoa(i+1) }
	}
	fmt.Fprintf(&b, "pub data %s%s : Type 0 where\n", name, params)
	for i, c := range in.Constructors {
		fmt.Fprintf(&b, "  %s : %s\n", constructorName(c), strings.Join(append(fields[i], whole), " → "))
	}
	for i, c := range in.Constructors {
		fmt.Fprintf(&b, "\nabbrev pub is'%s : %s%s → Bool\n", c.Name, arrow(implicit), arg)
		fmt.Fprintf(&b, "is'%s %s = true\n", c.Name, pattern(c, blank))
		for j, other := range in.Constructors {
			if j != i {
				fmt.Fprintf(&b, "is'%s %s = false\n", c.Name, pattern(other, blank))
			}
		}
	}
	seen := map[string]bool{}
	for i, c := range in.Constructors {
		for j, f := range c.Fields {
			if seen[f.Name()] {
				continue
			}
			seen[f.Name()] = true
			get := name + "'" + f.Name()
			fmt.Fprintf(&b, "\nabbrev pub %s : %s%s → %s → %s\n", get, arrow(implicit), fields[i][j], arg, fields[i][j])
			for _, other := range in.Constructors {
				if k := other.Index(f.Name()); k >= 0 {
					fmt.Fprintf(&b, "%s _ %s = x\n", get, pattern(other, func(i int) string {
						if i == k {
							return "x"
						}
						return "_"
					}))
				} else {
					fmt.Fprintf(&b, "%s z %s = z\n", get, pattern(other, blank))
				}
			}
		}
	}
	fmt.Fprintf(&b, "\nabbrev pub match'%s : %s{C : Type 1} → %s", name, implicit, arg)
	cases := ""
	for i := range in.Constructors {
		typ := "C"
		if len(fields[i]) > 0 {
			typ = "(" + strings.Join(append(slices.Clone(fields[i]), "C"), " → ") + ")"
		}
		b.WriteString(" → " + typ)
		cases += " c" + strconv.Itoa(i+1)
	}
	b.WriteString(" → C\n")
	for i, c := range in.Constructors {
		fmt.Fprintf(&b, "match'%s %s%s = c%d", name, pattern(c, numbered("x")), cases, i+1)
		for j := range c.Fields {
			fmt.Fprintf(&b, " x%d", j+1)
		}
		b.WriteString("\n")
	}
	if in.Recursive(t) {
		fmt.Fprintf(&b, "\nabbrev pub size'%s : %s%s → ℕ\n", name, arrow(implicit), arg)
		for _, c := range in.Constructors {
			sum := ""
			for j, f := range c.Fields {
				if types.Identical(f.Type(), t) {
					if sum != "" {
						sum += " + "
					}
					sum += fmt.Sprintf("size'%s x%d", name, j+1)
				}
			}
			switch {
			case sum == "":
				sum = "0"
			default:
				sum = "suc (" + sum + ")"
			}
			fmt.Fprintf(&b, "size'%s %s = %s\n", name, pattern(c, numbered("x")), sum)
		}
	}
	if hasFields(t, in, testable) {
		d.equalityTest(&b, t, in, name, arg, implicit, equal, tests, pattern, numbered)
	}
	d.out.WriteString(b.String() + "\n")
}

// testable is hasIdentity where the type parameters have a test, too.
func testable(t types.Type) bool {
	if _, ok := ir.ParameterOf(t); ok {
		return true
	}
	if c, ok := ir.ContentsOf(t); ok && c.Kind == ir.Seq {
		return testable(c.Elem)
	}
	if in, ok := ir.InductiveOf(t); ok {
		return hasFields(t, in, testable)
	}
	return hasIdentity(t)
}

// equalityTest prints eq'tree, which tests two values field by field.
func (d *definitions) equalityTest(b *strings.Builder, t types.Type, in ir.Inductive, name, arg, implicit, equal, tests string,
	pattern func(ir.Constructor, func(int) string) string, numbered func(string) func(int) string) {
	fresh := 0
	d.generic(func() {
		types_ := ""
		for _, a := range in.Args {
			p, _ := ir.ParameterOf(a)
			types_ += " {" + parameterName(p) + "}"
		}
		binders := implicit + equal
		if binders != "" {
			binders += "→ "
		}
		fmt.Fprintf(b, "\npub eq'%s : %sW.Eq %s\n", name, binders, arg)
		fmt.Fprintf(b, "eq'%s%s%s = record { same = same; sound = sound; refl = again }\n  where\n", name, types_, tests)
		equality := func(f *types.Var) string {
			if types.Identical(f.Type(), t) {
				return ""
			}
			return flat(d.identity(f.Type()))
		}
		fmt.Fprintf(b, "    same : %s → %s → Bool\n", arg, arg)
		for _, c := range in.Constructors {
			list := []string{}
			for i, f := range c.Fields {
				if e := equality(f); e == "" {
					list = append(list, fmt.Sprintf("same a%d b%d", i+1, i+1))
				} else {
					list = append(list, fmt.Sprintf("W.Eq.same %s a%d b%d", e, i+1, i+1))
				}
			}
			body := "true"
			if len(list) > 0 {
				body = list[len(list)-1]
				for _, x := range slices.Backward(list[:len(list)-1]) {
					body = "(" + x + ") && (" + body + ")"
				}
			}
			fmt.Fprintf(b, "    same %s %s = %s\n", pattern(c, numbered("a")), pattern(c, numbered("b")), body)
		}
		if len(in.Constructors) > 1 {
			b.WriteString("    same _ _ = false\n")
		}
		fmt.Fprintf(b, "\n    sound : (x y : %s) → same x y ≡ true → x ≡ y\n", strings.Trim(arg, "()"))
		for _, c := range in.Constructors {
			fmt.Fprintf(b, "    sound %s %s e =", pattern(c, numbered("a")), pattern(c, numbered("b")))
			if len(c.Fields) == 0 {
				b.WriteString(" refl\n")
				continue
			}
			b.WriteString("\n")
			at, out := "e", ""
			for i, f := range c.Fields {
				h := at
				if i < len(c.Fields)-1 {
					fresh++
					h = "h" + strconv.Itoa(i+1)
					fmt.Fprintf(b, "        let (%s, e%d) = E.and_true _ _ %s in\n", h, fresh, at)
					at = "e" + strconv.Itoa(fresh)
				}
				if e := equality(f); e == "" {
					out += fmt.Sprintf(" (sound a%d b%d %s i)", i+1, i+1, h)
				} else {
					out += fmt.Sprintf(" (W.Eq.sound %s a%d b%d %s i)", e, i+1, i+1, h)
				}
			}
			fmt.Fprintf(b, "        λ i. %s%s\n", constructorName(c), out)
		}
		if len(in.Constructors) > 1 {
			b.WriteString("    sound _ _ e = absurd cc\n")
		}
		fmt.Fprintf(b, "\n    again : (x : %s) → same x x ≡ true\n", strings.Trim(arg, "()"))
		for _, c := range in.Constructors {
			var facts []string
			for i, f := range c.Fields {
				if e := equality(f); e == "" {
					facts = append(facts, fmt.Sprintf("again a%d", i+1))
				} else {
					facts = append(facts, fmt.Sprintf("W.Eq.refl %s a%d", e, i+1))
				}
			}
			proof := "refl"
			if len(facts) > 0 {
				proof = "rw (" + strings.Join(facts, ", ") + ") refl"
			}
			fmt.Fprintf(b, "    again %s = %s\n", pattern(c, numbered("a")), proof)
		}
	})
}
