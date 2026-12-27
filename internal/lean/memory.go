package lean

import (
	"fmt"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints a translated function as a program over the typed heap
// model GV.Mem (lean/Memory.lean).
//
// The variables of the function are the fields of a structure. Expressions
// become `fun world «$s» => ...` over the memory and the variables. Each
// command of the IR has one counterpart in Lean, so all reasoning about
// loops, stores, calls and permissions happens there.
//
// The check* functions reject nodes the printer cannot express yet, so a
// generated program never silently drops part of the Go function.

// MemOpen opens the heap model in a generated module or a proof.
const MemOpen = "open GV\nopen GV.Mem\n"

type memoryPrinter struct{ valuePrinter }

func (m memoryPrinter) postcondition() valuePrinter {
	v := m.valuePrinter
	v.post = true
	return v
}

// Go names are quoted so that Lean keywords remain ordinary identifiers.
// Dotted suffixes and '$' cannot occur in a Go identifier, keeping source
// names, SSA versions and generated temporaries disjoint.
func sourceInputName(p *ir.Contract, i int) string {
	name := guard.Var(p.Signature.Params(), i).Name()
	if i < len(p.InputNames) {
		name = p.InputNames[i]
	}
	if name == "" || name == "_" {
		return fmt.Sprintf("$arg%d", i)
	}
	if isReserved(name) {
		name += ".arg"
	}
	return name
}

func inputName(p *ir.Contract, i int) term {
	return atom("«" + sourceInputName(p, i) + "»")
}

func (p valuePrinter) input(i int) term {
	if p.inputs == nil {
		return selectField(atom("«$args»"), i)
	}
	return inputName(p.inputs, i)
}

func inputPattern(p *ir.Contract) string {
	out := "()"
	for i := p.Signature.Params().Len() - 1; i >= 0; i-- {
		out = "(" + inputName(p, i).head + ", " + out + ")"
	}
	return out
}

// variable reads a field of the variables s.
func (p valuePrinter) variable(x ir.Var) term { return atom("«$s»." + p.field(x)) }

func (p valuePrinter) field(x ir.Var) string {
	return "«" + fieldName(guard.At(p.vars, int(x)).Name) + "»"
}

// A structure declares some names of its own.
func fieldName(name string) string {
	switch name {
	case "mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn", "ctorIdx":
		return name + ".var"
	}
	// The types of later fields refer to these.
	if isReserved(name) && 'A' <= name[0] && name[0] <= 'Z' {
		return name + ".var"
	}
	return name
}

func unsupported(what string) {
	guard.Reject("not yet supported by the heap model: %s", what)
}

// checkType rejects types the printer cannot name yet.
func checkType(t types.Type) {
	guard.Depth()
	if _, ok := logicalType(t); ok {
		return
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Array:
		checkType(x.Elem())
	case *types.Slice:
		if !ir.Endless(x.Elem()) {
			checkType(x.Elem())
		}
	case *types.Map:
		checkType(x.Key())
		if !ir.Endless(x.Elem()) {
			checkType(x.Elem())
		}
	case *types.Struct:
		for i := 0; i < x.NumFields(); i++ {
			checkType(x.Field(i).Type())
		}
	case *types.Tuple:
		for i := 0; i < x.Len(); i++ {
			checkType(x.At(i).Type())
		}
	}
}

// checkValue rejects an expression that the printer cannot express as a
// read of the current world.
func checkValue(v ir.Value) {
	guard.Depth()
	if v.Type != nil {
		checkType(v.Type)
	}
	if fn, ok := v.Node.(ir.FunctionOf); ok {
		checkValue(guard.Ptr(fn.Def).Body)
		return
	}
	for _, operand := range ir.Operands(v) {
		checkValue(operand)
	}
}

// at prints a value of the function body as a function of the memory and
// the variables.
func (m memoryPrinter) at(v ir.Value) term {
	checkValue(v)
	return inBody(m.value(v))
}

func inBody(e term) term { return app("fun world «$s» =>", e) }

// Links supplies concrete callees for differential testing only. A nil
// table retains contractual calls for the theorem and its dependency audit.
type Links []Linked

type Linked struct {
	Program *ir.Program
	Helpers Links
	name    string // the number that ends the names of its declarations
}

func sequence(cmds ...term) term {
	out := cmds[len(cmds)-1]
	for i := len(cmds) - 2; i >= 0; i-- {
		out = app("Cmd.seq", cmds[i], out)
	}
	return out
}

func (m memoryPrinter) set(x ir.Var, value term) term {
	field := m.field(x)
	return app("Cmd.set", inBody(value), lambda(atom("«$s» "+field), atom("{ «$s» with "+field+" := "+field+" }")))
}

func (m memoryPrinter) memCommand(p *ir.Program, links Links, e ir.Cmd) term {
	guard.Depth()
	next := func(cmd ir.Cmd) term { return m.memCommand(p, links, cmd) }
	switch x := e.(type) {
	case ir.Skip:
		return atom("Cmd.skip")
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Break:
		return atom("Cmd.brk")
	case ir.Continue:
		return atom("Cmd.cont")
	case ir.Block:
		if len(x.List) == 0 {
			return atom("Cmd.skip")
		}
		cmds := make([]term, len(x.List))
		for i, cmd := range x.List {
			cmds[i] = next(cmd)
		}
		return sequence(cmds...)
	case ir.Assign:
		checkValue(x.Value)
		return m.set(x.Var, m.value(x.Value))
	case ir.Check:
		return m.check(x)
	case ir.Return:
		return app("Cmd.ret", m.at(x.Result))
	case ir.Bind:
		return app("Cmd.bind", m.at(x.RHS), lambda(m.local(x.ID), next(x.Next)))
	case ir.If:
		return app("Cmd.branch", m.at(x.Test), next(x.Then), next(x.Else))
	case ir.Store:
		return m.memStore(x)
	case ir.New:
		return m.memNew(x, next(x.Next))
	case ir.Make:
		return m.memMake(x, next(x.Next))
	case ir.NewMap:
		return m.memNewMap(x, next(x.Next))
	case ir.Append:
		s, v := atom("«$appended»"), atom("«$element»")
		rest := lambda(m.local(x.ID), next(x.Next))
		if ir.Endless(x.Element.Type) {
			longer := atom("«$longer»")
			rest = lambda(longer, app("Cmd.bind", inBody(pure(app("Slice.as", atom("Unit"), longer))), rest))
		}
		cmd := app("appendCmd", nat(x.Layout), nat(x.Limit), zeroValue(x.Element.Type), named(x.Slice.Type, s), v, rest)
		return app("Cmd.bind", m.at(x.Slice), lambda(s, app("Cmd.bind", m.at(x.Element), lambda(v, cmd))))
	case ir.Call:
		rest := lambda(m.local(x.Result), next(x.Next))
		if links == nil {
			return app("Cmd.call", nat(uint(x.ID)), callee(p, x.ID, atom("initialWorld")), m.at(x.Args), rest)
		}
		target := guard.At(links, x.ID)
		callee := guard.Ptr(target.Program)
		return app("Cmd.inline (B := "+flat(resultType(callee.Contract))+")", m.at(x.Args), initialVars(callee, "Vars"+target.name), atom("body"+target.name), rest)
	case ir.Loop:
		if m.concrete && !ir.Executable(x.Measure) {
			guard.Reject("the model can't run a loop with a measure over sets, multisets or dicts")
		}
		invariant, holds := m.invariant(x.Invariant)
		return app("Cmd.loop", m.at(x.Test), invariant, holds, m.at(x.Measure), next(x.Body), next(x.Post))
	case ir.Range:
		slice, field := m.local(x.ID), m.field(x.Counter)
		count := m.variable(x.Counter)
		step := lambda(atom("«$s»"), atom("{ «$s» with "+field+" := "+count.head+" + 1 }"))
		invariant, holds := m.invariant(x.Invariant)
		loop := app("Cmd.range", app("Slice.size", slice), lambda(atom("«$s»"), count), step, invariant, holds, next(x.Body))
		return app("Cmd.bind", m.at(x.X), lambda(slice, sequence(m.set(x.Counter, pure(atom("0"))), loop)))
	}
	panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
}

// invariant prints the formula and the permissions of a loop invariant. What
// a borrow says about memory is part of the formula. Its permissions are not
// listed here, because the loop rule already keeps every borrow.
func (m memoryPrinter) invariant(v ir.Value) (term, term) {
	checkValue(v)
	holds := noAccess
	if !m.concrete {
		holds = m.access(v)
	}
	facts := m.sampled(v, m.value)
	if ir.DependsOnMemory(m.inputs.Borrows) {
		facts = both(m.sampled(m.inputs.Borrows, m.value), facts)
	}
	return inBody(facts), inBody(holds)
}

// check prints an assert. The concrete model can't evaluate every formula.
// The caller reports the asserts that it leaves out here.
func (m memoryPrinter) check(x ir.Check) term {
	checkValue(x.Formula)
	id, holds := nat(uint(x.ID)), atom("none")
	switch {
	case !m.concrete:
		if a := m.access(x.Formula); a.head != noAccess.head {
			holds = app("some", inBody(a))
		}
	case !ir.Executable(x.Formula):
		return atom("Cmd.skip")
	case m.linked:
		id = nat(uint(0)) // the number would refer to another contract
	}
	return app("Cmd.check", id, m.at(x.Formula), holds)
}

// memMake allocates the backing of make([]T, n, c) with every slot zero
// and passes the fresh descriptor on. The sizes are read after the
// allocation, which changes no existing location.
func (m memoryPrinter) memMake(x ir.Make, next term) term {
	elem := guard.Expect[types.Slice](guard.Underlying(x.Type)).Elem()
	checkType(elem)
	checkValue(x.Length)
	checkValue(x.Capacity)
	a, b, id := atom("«$x»"), atom("«$y»"), atom("«$obj»")
	slice := app("freshSlice", elementType(elem), id, nat(x.Limit), asInt(a, x.Length.Type), asInt(b, x.Capacity.Type))
	fresh := bindValue(m.value(x.Length), a, bindValue(m.value(x.Capacity), b, slice))
	bound := lambda(id, app("Cmd.bind", inBody(fresh), lambda(m.local(x.ID), next)))
	if x.Elements == nil {
		return app("Cmd.alloc", app("fun world _ =>", app("zeros", dataType(elem), zeroValue(elem), atom("world"))), bound)
	}
	items, list := atom("«$items»"), pure(app("[] :", app("List", dataType(elem))))
	for _, e := range slices.Backward(x.Elements) {
		checkValue(e)
		list = app("lift2", atom("List.cons"), m.value(e), list)
	}
	return app("Cmd.bind", inBody(list), lambda(items,
		app("Cmd.alloc", app("fun world _ =>", app("listed", zeroValue(elem), items, atom("world"))), bound)))
}

// memNewMap allocates an empty map.
func (m memoryPrinter) memNewMap(x ir.NewMap, next term) term {
	t := guard.Expect[types.Map](guard.Underlying(x.Type))
	checkType(t)
	id := atom("«$obj»")
	return app("Cmd.alloc", atom("(fun world _ => noEntries world)"), lambda(id,
		app("Cmd.bind", inBody(pure(app("Dict.new", dataType(t.Key()), elementType(t.Elem()), id))), lambda(m.local(x.ID), next))))
}

// memNew allocates an object and binds the pointer to it. The value is
// computed first, in the world before the allocation.
func (m memoryPrinter) memNew(x ir.New, next term) term {
	v, id := atom("«$x»"), atom("«$obj»")
	slots := []term{v}
	if st, ok := guard.Underlying(x.Value.Type).(*types.Struct); ok {
		slots = nil
		for i := range st.NumFields() {
			slots = append(slots, selectField(v, i))
		}
	}
	cells := atom("[]")
	for i := len(slots) - 1; i >= 0; i-- {
		cells = app("List.cons", app("Mem.enc", slots[i]), cells)
	}
	ptr := app("Ref.new", targetType(x.Value.Type), id)
	return app("Cmd.bind", m.at(x.Value), lambda(v,
		app("Cmd.alloc", app("fun world _ =>", app("cells", cells, atom("world"))), lambda(id,
			app("Cmd.bind", inBody(pure(ptr)), lambda(m.local(x.ID), next))))))
}

// memStore writes one element, map entry or pointed-to location.
func (m memoryPrinter) memStore(x ir.Store) term {
	checkValue(x.Root)
	checkValue(x.Value)
	a, b, c := atom("«$x»"), atom("«$y»"), atom("«$z»")
	root, value := m.value(x.Root), app("lift1", atom("Mem.enc"), m.value(x.Value))
	var loc term
	switch guard.Underlying(x.Root.Type).(type) {
	case *types.Pointer:
		loc = app("Ref.slot", a, nat(uint(x.Field)))
	case *types.Slice:
		index := *guard.Ptr(x.Index)
		checkValue(index)
		loc = bindValue(m.value(index), b, app("GV.Mem.element", a, asInt(b, index.Type)))
	case *types.Map:
		// The whole map is one location. The store replaces its entries.
		key := *guard.Ptr(x.Index)
		checkValue(key)
		loc = app("Dict.slot", a)
		value = bindValue(root, a, bindValue(m.value(key), b, bindValue(m.value(x.Value), c,
			pure(app("Dict.update", atom("world"), named(x.Root.Type, a), b, c)))))
	default:
		unsupported("this store")
	}
	return app("Cmd.store", inBody(bindValue(root, a, loc)), inBody(value))
}

func isString(t types.Type) bool {
	u, ok := guard.Underlying(t).(*types.Basic)
	return ok && u.Kind() == types.String
}

func stringFits(s term) term {
	return pure(app("decide", app("LT.lt", app("List.length", s), atom("wordLimit"))))
}

// memExternResults adds the same bound for the strings that an assumed
// function returns. Without it a caller could not pass them on.
func memExternResults(p *ir.Contract, post term) term {
	results := p.Signature.Results()
	for i := results.Len() - 1; i >= 0; i-- {
		if !isString(results.At(i).Type()) {
			continue
		}
		r := atom("«$result»")
		if results.Len() > 1 {
			r = selectField(r, i)
		}
		post = app("both", stringFits(r), post)
	}
	return post
}

// formula joins the parts of a precondition or postcondition.
func formula(parts ...term) term {
	out := pure(atom("true"))
	for i := len(parts) - 1; i >= 0; i-- {
		out = both(parts[i], out)
	}
	return out
}

// memPre prints the precondition. It adds that each string argument's
// byte length fits in an int: Go guarantees this, and permissions
// name locations only, so the fact goes into the precondition.
func (m memoryPrinter) memPre(p *ir.Contract) term {
	ps := p.Signature.Params()
	var parts []term
	for i := range ps.Len() {
		if isString(ps.At(i).Type()) {
			parts = append(parts, stringFits(m.input(i)))
		}
	}
	return formula(append(parts, m.sampled(p.Pre, m.value), m.sampled(p.Borrows, m.value))...)
}

// memPost prints the postcondition. What a borrow says holds again on
// exit, which is worth a clause only if memory can change it.
func (m memoryPrinter) memPost(p *ir.Contract) term {
	v := m.postcondition()
	parts := []term{m.sampled(p.Post, v.value)}
	if ir.DependsOnMemory(p.Borrows) {
		parts = append([]term{m.sampled(p.Borrows, v.value)}, parts...)
	}
	post := formula(parts...)
	if p.Extern {
		post = memExternResults(p, post)
	}
	return post
}

// memContract prints a GV.Mem.Contract literal.
func (m memoryPrinter) memContract(b *strings.Builder, p *ir.Contract) {
	checkType(p.Signature.Params())
	checkType(p.Signature.Results())
	for _, v := range []ir.Value{p.Borrows, p.Pre, p.Post} {
		checkValue(v)
	}
	b.WriteString("{")
	field := func(name, binders string, value term) {
		b.WriteString("\n  " + name + " := fun world " + inputPattern(p) + binders + " =>\n    ")
		value.write(b, 4)
	}
	accesses := func(name, binders string, value term) {
		if value.head != noAccess.head && !m.concrete {
			field(name, binders, value)
		}
	}
	accesses("keeps", "", m.access(p.Borrows))
	accesses("takes", "", m.access(p.Pre))
	accesses("gives", " «$result» finalWorld", m.postcondition().access(p.Post))
	field("pre", "", m.memPre(p))
	field("post", " «$result» finalWorld", m.memPost(p))
	b.WriteString("\n}")
}

// memSignature prints the input and result types.
func memSignature(b *strings.Builder, p *ir.Contract) {
	inputType(p).write(b, 30)
	b.WriteByte(' ')
	resultType(p).write(b, 30)
}

func resultType(p *ir.Contract) term {
	results := p.Signature.Results()
	if results.Len() == 1 {
		return dataType(results.At(0).Type())
	}
	return tupleType(results)
}

const memHeader = "-- Generated by go-verify. Edit your theorem in proofs/.\nimport Memory\n"

// Sets and multisets have no executable definition.
const memStart = MemOpen + "noncomputable section\n\n"

// DefinitionModule prints the module of a contract file's definitions.
func DefinitionModule(file *ir.DefinitionFile) string {
	return checkNames("-- Generated by go-verify. State lemmas about these definitions in proofs/Lemmas/.\nimport Memory\n" +
		memStart + definitionBody(guard.Ptr(file)))
}

// CheckDefinition rejects a definition that has no Lean form.
func CheckDefinition(def *ir.Definition) {
	def = guard.Ptr(def)
	for _, p := range def.Params {
		checkType(p.Type)
	}
	checkValue(def.Body)
}

func definitionBody(file *ir.DefinitionFile) string {
	var b strings.Builder
	b.WriteString("namespace " + file.Module + "\n\n")
	m := &module{defining: file}
	p := valuePrinter{defs: m.definitions(&b, "", file)}
	for _, def := range file.Defs {
		if ir.IsAssertion(def.Body.Type) {
			p.defineAccess(def)
		}
		p.define(def)
	}
	b.WriteString("end " + file.Module + "\n\n")
	return b.String()
}

// printVars declares the structure of a function's variables.
func printVars(b *strings.Builder, name string, p *ir.Program) {
	b.WriteString("structure " + name + " where\n")
	for _, v := range p.Vars {
		b.WriteString("  «" + fieldName(v.Name) + "» : ")
		if v.Type == nil {
			b.WriteString("Nat")
		} else {
			dataType(v.Type).write(b, 4)
		}
		b.WriteByte('\n')
	}
	b.WriteByte('\n')
}

// initialVars computes the variables on entry from the arguments.
func initialVars(p *ir.Program, name string) term {
	m := valuePrinter{inputs: p.Contract}
	fields := make([]string, len(p.Vars))
	for i, v := range p.Vars {
		var value strings.Builder
		value.WriteString("«" + fieldName(v.Name) + "» := ")
		switch x := v.Init.Node.(type) {
		case ir.Input:
			m.input(int(x)).write(&value, 0)
		default:
			if v.Type == nil {
				value.WriteString("0")
			} else {
				zeroValue(v.Type).write(&value, 0)
			}
		}
		fields[i] = value.String()
	}
	body := "({ " + strings.Join(fields, ", ") + " } : " + name + ")"
	if len(fields) == 0 {
		body = name + ".mk"
	}
	return app("fun "+inputPattern(p.Contract)+" =>", atom(body))
}

// MemModule prints a program over the typed heap GV.Mem.
func MemModule(p *ir.Program) string {
	body, m := memProgram(p)
	return checkNames(memHeader + m.imports() + memStart + body)
}

// Imports lists the contract files whose definition modules MemModule imports.
func Imports(p *ir.Program) []*ir.DefinitionFile {
	_, m := memProgram(p)
	return m.used
}

func memProgram(p *ir.Program) (string, *module) {
	if p == nil {
		guard.Reject("missing Lean program")
	}
	contract := guard.Ptr(p.Contract)
	mod := &module{own: contract.Definitions}
	var b strings.Builder
	var defs strings.Builder
	for id, c := range p.Helpers {
		c = guard.Ptr(c)
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		memSignature(&b, c)
		b.WriteString(" := ")
		memoryPrinter{valuePrinter{inputs: c, defs: mod.definitions(&defs, helper(id).head+".", c.Definitions)}}.memContract(&b, c)
		b.WriteString("\n\n")
	}
	printVars(&b, "Vars", p)
	m := memoryPrinter{valuePrinter{inputs: contract, vars: p.Vars, locals: p.LocalNames, defs: mod.definitions(&defs, "", contract.Definitions)}}
	b.WriteString("@[go_helpers] def spec : Contract ")
	memSignature(&b, contract)
	b.WriteString(" := ")
	m.memContract(&b, contract)
	if r := p.Recursion; r != nil {
		checkValue(r.Measure)
		b.WriteString("\n\n@[go_helpers] def limit : World → ")
		inputType(contract).write(&b, 4)
		b.WriteString(" → Expr Int := fun world " + inputPattern(contract) + " =>\n  ")
		m.value(r.Measure).write(&b, 2)
	}
	b.WriteString("\n\ndef program : Program ")
	memSignature(&b, contract)
	b.WriteString(" := {\n  spec := spec\n  Vars := Vars\n  vars := ")
	initialVars(p, "Vars").write(&b, 10)
	b.WriteString("\n  body := fun initialWorld " + inputPattern(contract) + " =>\n    ")
	m.memCommand(p, nil, p.Body).write(&b, 4)
	names := func(field string, list []string) {
		b.WriteString("\n  " + field + " := [")
		for i, name := range list {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(strconv.Quote(name))
		}
		b.WriteByte(']')
	}
	args := make([]string, contract.Signature.Params().Len())
	for i := range args {
		args[i] = sourceInputName(contract, i)
	}
	names("argNames", args)
	if len(p.HelperNames) > 0 {
		names("helperNames", p.HelperNames)
	}
	if len(p.Helpers) > 0 {
		b.WriteString("\n  deps := fun initialWorld " + inputPattern(contract) + " «$o» => ")
		deps := atom("True")
		for i := len(p.Helpers) - 1; i >= 0; i-- {
			deps = app("And", app("Meets", atom("«$o»"), nat(uint(i)), callee(p, i, atom("initialWorld"))), deps)
		}
		deps.write(&b, 18)
	}
	b.WriteString("\n}\n")
	return mod.aliases() + defs.String() + b.String(), mod
}

// callee is the contract that a call relies on. A recursive call must also
// make the measure smaller than it is on entry.
func callee(p *ir.Program, id int, entry term) term {
	if p.Recursion == nil || p.Recursion.Helper != id {
		return helper(id)
	}
	return app("Contract.below", helper(id), atom("limit"), app("eval", app("limit", entry, atom(inputPattern(p.Contract)))))
}

// sampled prints a contract formula. The concrete model can't evaluate a
// formula about sets, multisets or dicts, and reports it as unsupported.
func (m memoryPrinter) sampled(v ir.Value, print func(ir.Value) term) term {
	if m.concrete && !ir.Executable(v) {
		return app("Expr.quant", atom("true"), atom("(fun _ : Unit => True)"), atom("(fun _ => Expr.pure true)"))
	}
	return print(v)
}

// Each linked function has its own arguments and variables.
func concreteBody(p *ir.Program, links Links, linked bool) term {
	m := memoryPrinter{valuePrinter{inputs: p.Contract, vars: p.Vars, locals: p.LocalNames, concrete: true, linked: linked}}
	if links == nil {
		links = Links{}
	}
	return app("fun initialWorld "+inputPattern(p.Contract)+" =>", m.memCommand(p, links, p.Body))
}

// printLinks declares the variables and the body of each linked callee, the
// callees of its own first. Each call refers to them, so a function that is
// called twice is printed once.
func printLinks(b *strings.Builder, links Links, count *int) {
	guard.Depth()
	for i := range links {
		*count++
		name := strconv.Itoa(*count)
		links[i].name = name
		printLinks(b, links[i].Helpers, count)
		callee := guard.Ptr(links[i].Program)
		printVars(b, "Vars"+name, callee)
		b.WriteString("def body" + name + " : World → ")
		inputType(callee.Contract).write(b, 4)
		b.WriteString(" → Cmd Vars" + name + " ")
		resultType(callee.Contract).write(b, 4)
		b.WriteString(" :=\n  ")
		concreteBody(callee, links[i].Helpers, true).write(b, 2)
		b.WriteString("\n\n")
	}
}

// Runnable uses the same body printer with local calls linked. Only the
// executable contract clauses are sampled. Ownership and frame properties
// remain obligations of the original program.
func Runnable(p *ir.Program, links Links) string {
	return RunnableSet([]RunCase{{p, links}})
}

// A RunCase is one program of a RunnableSet with its linked helpers.
type RunCase struct {
	Program *ir.Program
	Links   Links
}

// RunnableSet serves several programs from one Lean process, so their
// common imports load once. Each program is in its own namespace. A
// request with the case's index selects it, and case 0 answers first.
func RunnableSet(cases []RunCase) string {
	var b strings.Builder
	b.WriteString("import Runner\n")
	for i, c := range cases {
		if len(cases) > 1 {
			b.WriteString("\nnamespace GVCase" + strconv.Itoa(i) + "\n")
		}
		runnableCase(&b, guard.Ptr(c.Program), c.Links)
		if len(cases) > 1 {
			b.WriteString("\nend GVCase" + strconv.Itoa(i) + "\n")
		}
	}
	b.WriteString("\ndef main : IO Unit := GV.Concrete.serveCases #[")
	for i := range cases {
		if i > 0 {
			b.WriteString(", ")
		}
		if len(cases) > 1 {
			b.WriteString("GVCase" + strconv.Itoa(i) + ".")
		}
		b.WriteString("observe")
	}
	b.WriteString("]\n")
	return checkNames(b.String())
}

func runnableCase(b *strings.Builder, p *ir.Program, links Links) {
	program, mod := memProgram(p)
	b.WriteString(memStart)
	for _, file := range mod.used {
		b.WriteString(definitionBody(file))
	}
	b.WriteString(program)
	b.WriteString("\nend\n\n")
	count := 0
	printLinks(b, links, &count)
	b.WriteString("def concrete : Program ")
	memSignature(b, p.Contract)
	// Print the contract again rather than refer to that of the program,
	// which has no executable code if it uses sets, multisets or dicts.
	m := memoryPrinter{valuePrinter{inputs: p.Contract, concrete: true}}
	b.WriteString(" := {\n  Vars := Vars\n  vars := ")
	initialVars(p, "Vars").write(b, 10)
	b.WriteString("\n  body := ")
	concreteBody(p, links, false).write(b, 4)
	b.WriteString("\n  spec := ")
	m.memContract(b, p.Contract)
	b.WriteString(" }\n\ndef observe : List Nat → GV.Concrete.Reply := GV.Concrete.observeCase concrete ")
	written := atom("[]")
	for i := range p.Signature.Params().Len() {
		if p.WritesInput(i) {
			written = app("HAppend.hAppend", written, app("GV.Concrete.Codec.write", atom("out"), selectField(atom("args"), i)))
		}
	}
	app("fun out args =>", written).write(b, 2)
	b.WriteByte('\n')
}
