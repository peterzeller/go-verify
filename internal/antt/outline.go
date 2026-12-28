package antt

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// The outline is the first version of a proof file. It follows V.vc through
// the printed program, writes the steps that every proof needs, such as who
// owns what after a store, and leaves a hole for each fact about the algorithm.
//
// Nothing relies on it: antt checks the outline like any proof, and a step
// that isn't sure to hold is a hole.

type named struct {
	name  string
	value term
}

// loopInfo is what a loop says beside its term.
type loopInfo struct {
	outer   bool     // no loop is around it, so its conditions have names
	changed []string // the variables with any value in an iteration
	before  []string // the variables that keep a value from before the loop
	locals  []string // the values bound around it
	counter string   // the hidden variable of a range loop
}

// place is a point on a path through the program.
type place struct {
	world string            // the current world, or "" for a longer term
	held  string            // proves what the function holds, or ""
	extra string            // the loop whose own permissions held includes
	known map[string]string // the values of variables `s.x` and locals `v1`
	index []position        // the range loops around it
}

// position is the element that a range loop is at.
type position struct{ slice, count, name string }

// after follows a path when a command ends in C.next, C.brk, C.cont or C.ret.
type after func(end string, at place) string

type outline struct {
	defs   *definitions
	holes  map[string]int
	names  map[string]int
	paths  int
	steps  int
	calls  int
	loops  int               // outer loops
	proved map[string]string // the statements of the named loops
	parts  strings.Builder   // their proofs
}

// A proof for more paths or commands than this is easier to read with lemmas
// that the author chooses, such as one for what follows an `if`.
const (
	maxPaths = 10
	maxSteps = 400
)

// Outline starts a user's proof file for the program with the given key.
func Outline(p *ir.Program, key string) string {
	_, defs := module(p)
	o := &outline{defs: defs, holes: map[string]int{}, names: map[string]int{}, proved: map[string]string{}, calls: len(guard.Ptr(p).Helpers)}
	for _, l := range defs.loops {
		if l.outer {
			o.loops++
		}
	}
	start := place{world: "w", held: "(unchanged start)", known: map[string]string{}}
	if o.none("spec_keeps") && o.none("spec_takes") {
		start.held = "nothing"
	} else if !o.none("spec_takes") {
		start.extra = "spec"
	}
	for _, v := range defs.vars {
		start.set("s."+v.name, o.text(v.value, start))
	}
	goal := o.command(defs.bodies["body"], start, func(end string, at place) string { return o.hole("unreachable") })
	defined := o.defined(defs.bodies["spec_pre"])
	if strings.Contains(defined, "?") {
		defined = o.hole("defined")
	}
	proof := ""
	if o.parts.Len() > 0 {
		params := "(w : World) (q : Shares) (args : G.Args) (o : Calls) (start : Start G.spec q w args)"
		if o.calls > 0 {
			params += "\n    (deps : G.deps w args o)"
		}
		if !o.trivial("spec_pre") {
			params += "\n    (requires : Says (G.spec_pre w args))"
		}
		proof = "mod _ " + params + " where\n" + shifted(o.parts.String()) + "\n"
	}
	proof += "pub conditions : Conditions G.program\nconditions w q args o start deps =\n    (" + defined + ", λ requires.\n      " + indent(goal, 6) + ")\n"
	return importing(proof, key) + "\n" + proof
}

// body is a definition without the state that the parts of a loop depend on.
func (o *outline) body(name string) term {
	t := o.defs.bodies[name]
	if strings.HasPrefix(t.head, "λ ") {
		_, t = open(t)
	}
	return t
}

func (o *outline) none(name string) bool    { return o.body(name).head == noAccess.head }
func (o *outline) trivial(name string) bool { return isTrivial(o.body(name)) }

func (o *outline) hole(name string) string {
	o.holes[name]++
	if n := o.holes[name]; n > 1 {
		return fmt.Sprintf("?%s%d", name, n)
	}
	return "?" + name
}

// fresh names something that the proof binds.
func (o *outline) fresh(name string) string {
	o.names[name]++
	if n := o.names[name]; n > 1 {
		return fmt.Sprintf("%s%d", name, n)
	}
	return name
}

// indent shifts all lines but the first.
func indent(s string, n int) string {
	return strings.ReplaceAll(s, "\n", "\n"+strings.Repeat(" ", n))
}

// shifted puts declarations into a section.
func shifted(s string) string {
	var b strings.Builder
	for line := range strings.Lines(s) {
		if line != "\n" {
			b.WriteString("  ")
		}
		b.WriteString(line)
	}
	return strings.TrimRight(b.String(), "\n") + "\n"
}

// join proves a conjunction as V.vc nests it, one pair in another. The parts
// that can't fail are left out.
func join(rest string, parts ...string) string {
	line := " "
	if !strings.HasPrefix(rest, "record {") {
		line = "\n"
	}
	for _, p := range slices.Backward(parts) {
		rest = "(" + p + "," + line + rest + ")"
		line = " "
	}
	return rest
}

func fields(list ...string) string {
	var b strings.Builder
	b.WriteString("record {\n")
	for i := 0; i < len(list); i += 2 {
		b.WriteString("  " + list[i] + " = " + indent(list[i+1], 2) + ";\n")
	}
	return b.String() + "}"
}

func (p *place) set(name, value string) {
	known := make(map[string]string, len(p.known)+1)
	for k, v := range p.known {
		known[k] = v
	}
	known[name] = value
	p.known = known
}

// open splits the λ that the printer wrote.
func open(t term) (string, term) {
	names, ok := strings.CutPrefix(t.head, "λ ")
	if !ok || len(t.args) != 1 {
		guard.Reject("the outline expects a function")
	}
	return strings.TrimSuffix(names, "."), t.args[0]
}

var identifier = regexp.MustCompile(`[\pL_][\pL\pN_.']*`)

// text spells a value for the proof, or is empty if it depends on the heap or
// on a value that has no short name.
func (o *outline) text(t term, at place) string {
	ok := true
	out := identifier.ReplaceAllStringFunc(flat(t), func(id string) string {
		root, _, _ := strings.Cut(id, ".")
		switch {
		case root == "s" || at.known[id] != "":
			v := at.known[id]
			ok = ok && v != ""
			return v
		case id == "entry":
			return "w"
		case o.defs.taken[id]:
			return "G." + id
		case root == "now" || root == "final" || root == "result" || bound_.MatchString(root):
			ok = false
		}
		return id
	})
	if !ok || strings.Contains(out, "λ") || len(out) > 80 {
		return ""
	}
	return out
}

// What the printer names itself: locals, sizes and the like.
var bound_ = regexp.MustCompile(`^(v|x|i|obj|items|last|longer)[0-9]+$`)

// value is what a plain expression computes to.
func (o *outline) value(e term, at place) string {
	if e.head != "E.pure" {
		return ""
	}
	return o.text(e.args[0], at)
}

// plain mirrors E.plain: the expression can't fail, by its shape alone.
func plain(e term) bool {
	if strings.HasPrefix(e.head, "E.pure") { // it may name its type
		return true
	}
	switch e.head {
	case "E.bind":
		_, rest := open(e.args[1])
		return plain(e.args[0]) && plain(rest)
	case "E.lift1":
		return plain(e.args[1])
	case "E.lift2":
		return plain(e.args[1]) && plain(e.args[2])
	case "E.branch":
		return plain(e.args[1]) && plain(e.args[2])
	case "E.both", "E.either":
		return plain(e.args[0]) && plain(e.args[1])
	}
	return false
}

// safety proves what V.vc asks of an expression, as E.checked lists it.
func (o *outline) safety(e term, at place) []string {
	switch {
	case plain(e):
		return nil
	case e.head == "E.lift1":
		return o.safety(e.args[1], at)
	case e.head == "E.lift2":
		return append(o.safety(e.args[1], at), o.safety(e.args[2], at)...)
	case e.head == "E.both" || e.head == "E.either":
		first := o.safety(e.args[0], at)
		if plain(e.args[1]) {
			return first
		}
		return append(first, o.hole("safe")) // only if the first operand asks for it
	case e.head == "E.bind":
		_, rest := open(e.args[1])
		return append(o.safety(e.args[0], at), o.safety(rest, at)...)
	case e.head == "W.element":
		if p, ok := o.position(e.args[0], e.args[1], at); ok {
			return []string{"places " + p.name}
		}
	case e.head == "W.read":
		if p, ok := o.position(e.args[2], e.args[3], at); ok && at.extra == "" && at.held != "" && at.world != "" {
			switch o.borrowed(p, at) {
			case "A.reading":
				return []string{"reads " + p.name + " " + at.world + " (readable " + p.slice + " start.part " + at.held + ")"}
			case "A.writing":
				return []string{"reads_own " + p.name + " " + at.world + " (writable " + p.slice + " " + at.held + ")"}
			}
		}
	}
	return []string{o.hole("safe")}
}

// position finds the range loop that is at this element.
func (o *outline) position(slice, index term, at place) (position, bool) {
	if index.head != "W.to_int" {
		return position{}, false
	}
	if slice.head == "W.slice_of" { // only a label for the elements
		slice = slice.args[1]
	}
	s, i := o.text(slice, at), o.text(index.args[0], at)
	for _, p := range at.index {
		if s == p.slice && i == "(W.word "+p.count+")" {
			return p, true
		}
	}
	return position{}, false
}

// borrowed is the permission that the function has for the whole slice, if
// that is all it borrows.
func (o *outline) borrowed(p position, at place) string {
	keeps := o.defs.bodies["spec_keeps"]
	if len(keeps.args) != 1 || keeps.args[0].head != "W.slice_region" || !o.none("spec_takes") || o.text(keeps.args[0].args[0], at) != p.slice {
		return ""
	}
	return keeps.head
}

// holds proves that the function has its borrows and the permissions of the
// named definition.
func (o *outline) holds(name string, at place) string {
	switch {
	case o.none("spec_keeps") && o.none("spec_takes") && o.none(name):
		return "nothing"
	case at.held != "" && (at.extra == "" && o.none(name) || at.extra == name && o.text(o.body(name), place{}) != ""):
		return at.held
	}
	return o.hole("owned")
}

// moves reports whether the borrows depend on the heap.
func (o *outline) moves() bool {
	return slices.Contains(identifier.FindAllString(flat(o.defs.bodies["spec_keeps"]), -1), "now")
}

func (o *outline) defined(f term) string {
	switch f.head {
	case "E.that", "E.all_", "E.one_":
		return "tt"
	case "E.also", "E.implies":
		return "(" + o.defined(f.args[0]) + ", λ _. " + o.defined(f.args[1]) + ")"
	case "E.when":
		return "λ _. " + o.defined(f.args[1])
	case "E.each", "E.some_", "E.every":
		_, body := open(f.args[1])
		if f.head == "E.every" {
			return "λ _. " + o.defined(body)
		}
		return "λ _ _. " + o.defined(body)
	case "E.need":
		if plain(f.args[0]) {
			_, body := open(f.args[1])
			return o.defined(body)
		}
	}
	return "?"
}

// command proves V.vc of a command.
func (o *outline) command(c term, at place, next after) string {
	if o.steps++; o.steps > maxSteps {
		return o.hole("rest")
	}
	switch c.head {
	case "C.skip":
		return next("C.next", at)
	case "C.brk", "C.cont":
		return next(c.head, at)
	case "C.seq":
		return o.command(c.args[0], at, func(end string, at place) string {
			if end != "C.next" {
				return next(end, at)
			}
			return o.command(c.args[1], at, next)
		})
	case "C.set":
		_, e := open(c.args[0])
		_, set := open(c.args[1])
		name := strings.TrimSuffix(strings.TrimPrefix(set.head, "record s { "), " = y }")
		safe, value := o.safety(e, at), o.value(e, at)
		at.set("s."+name, value)
		return join(next("C.next", at), safe...)
	case "C.bind":
		_, e := open(c.args[0])
		v, rest := open(c.args[1])
		safe, value := o.safety(e, at), o.value(e, at)
		at.set(v, value)
		return join(o.command(rest, at, next), safe...)
	case "C.branch":
		_, e := open(c.args[0])
		safe := o.safety(e, at)
		if o.paths++; o.paths > maxPaths {
			return join(o.hole("branch"), safe...)
		}
		yes, no := o.fresh("yes"), o.fresh("no")
		return join(fields("then", "λ "+yes+". "+o.command(c.args[1], at, next), "otherwise", "λ "+no+". "+o.command(c.args[2], at, next)), safe...)
	case "C.store":
		return o.store(c, at, next)
	case "C.alloc":
		id, rest := open(c.args[1])
		at.set(id, "")
		if at.world != "" {
			at.set(id, at.world+".next")
		}
		at.world, at.held = "", ""
		return o.command(rest, at, next)
	case "C.call":
		return o.call(c, at, next)
	case "C.check":
		_, e := open(c.args[1])
		_, a := open(c.args[2])
		says, lent := "tt", "nothing_asked"
		if !isTrivial(e) {
			says = o.hole("assert")
		}
		if a.head != noAccess.head {
			lent = o.hole("lent")
		}
		return "(" + says + ", " + lent + ",\n" + next("C.next", at) + ")"
	case "C.ret":
		_, e := open(c.args[0])
		safe, ensures := o.safety(e, at), "λ _ _. tt"
		if !o.trivial("spec_post") {
			ensures = "λ back can. " + o.hole("ensures")
		}
		return join("finishes "+o.holds("spec_gives", at)+" "+ensures, safe...)
	case "C.append":
		return o.hole("append")
	case "C.reject":
		return o.hole("unreachable")
	}
	if name, _, ok := strings.Cut(strings.TrimPrefix(c.head, "("), " "); ok && o.defs.bodies[name].head != "" {
		return o.loop(name, at, next)
	}
	return o.hole("rest")
}

func (o *outline) store(c term, at place, next after) string {
	_, to := open(c.args[0])
	_, value := open(c.args[1])
	owned, safe := "", append(o.safety(to, at), o.safety(value, at)...)
	if to.head == "W.element" && at.extra == "" && at.held != "" && at.world != "" {
		if p, ok := o.position(to.args[0], to.args[1], at); ok && o.borrowed(p, at) == "A.writing" {
			owned = "stores " + p.name + " " + at.world + " (writable " + p.slice + " " + at.held + ")"
		}
	}
	if owned == "" {
		owned = o.hole("writable")
	}
	at.world = ""
	switch {
	case at.held == "nothing" || at.held == "":
	case o.moves():
		at.held = ""
	default:
		at.held = "(after_store " + at.held + ")"
	}
	return join(fields("owned", owned, "then", next("C.next", at)), safe...)
}

func (o *outline) call(c term, at place, next after) string {
	id := c.args[0].head
	_, e := open(c.args[2])
	v, rest := open(c.args[3])
	safe := o.safety(e, at)
	meets := "deps"
	if o.calls > 1 {
		meets += "." + id
	}
	lent := "nothing_lent"
	if !o.none("helper"+id+"_keeps") || !o.none("helper"+id+"_takes") {
		lent = o.hole("lent")
	}
	requires := "λ _ _. tt"
	if !o.trivial("helper" + id + "_pre") {
		requires = "λ lent can. " + o.hole("requires")
	}
	result, now, returned := o.fresh("r"), o.fresh("later"), o.fresh("returned")
	at.set(v, result)
	at.world, at.held = now, ""
	return join(fields("meets", meets, "lent", lent, "requires", requires,
		"then", "λ "+result+" "+now+" _ _ "+returned+". "+o.command(rest, at, next)), safe...)
}

// loop proves the conditions of a loop. The body and the exit of an outer
// loop become declarations, which antt caches one by one.
func (o *outline) loop(name string, at place, next after) string {
	info, c := o.defs.loops[name], o.defs.bodies[name]
	statement, named := o.statement(name, at)
	if old, ok := o.proved[name]; ok && (!named || old != statement) {
		return o.hole("loop") // the other path gets here with other values
	}
	isRange := c.head == "C.range"
	now, u, here, test := o.fresh("now"), o.fresh("u"), o.fresh("here"), o.fresh("test")

	inside := place{world: now, held: here + ".owned", known: at.known, index: at.index}
	if !o.none(name + "_holds") {
		inside.extra = name + "_holds"
	}
	for _, v := range info.changed {
		inside.set("s."+v, u+"."+v)
	}
	outside := inside
	invariant := func(when string) string {
		if o.trivial(name + "_invariant") {
			return "tt"
		}
		return o.hole("invariant_" + when)
	}
	var statements, rest term
	binding, less := "", "(below "+test+")"
	bounded := ""
	first := o.holds(name+"_holds", at)
	if isRange {
		statements = c.args[6]
		size := c.args[1]
		if slice := o.text(size.args[0], at); size.head == "W.Slice.size" && slice != "" {
			p := position{slice, u + "." + info.counter, o.fresh("at")}
			inside.index = append(slices.Clip(inside.index), p)
			less = p.name + ".inside"
			binding = "let " + p.name + " = index " + p.slice + " {i = " + p.count + "} " + test + " in\n"
		}
	} else {
		statements, rest = c.args[5], c.args[6]
		bounded = " " + o.hole("bounded_start")
	}
	start := invariant("start")
	again := func(at place) string {
		held := o.holds(name+"_holds", at)
		if isRange {
			return "goes_on " + less + " " + held + " " + invariant("next")
		}
		return "continues " + held + " " + o.hole("bounded_next") + " " + o.hole("decreases") + " " + invariant("next")
	}
	body := o.command(statements, inside, func(end string, at place) string {
		switch end {
		case "C.brk":
			return next("C.next", at)
		case "C.next", "C.cont":
			if isRange {
				return again(at)
			}
			return o.command(rest, at, func(end string, at place) string { return again(at) })
		}
		return next(end, at)
	})
	exit := next("C.next", outside)
	names := now + " " + u + " " + here + " " + test
	body = binding + body
	if named {
		if _, ok := o.proved[name]; !ok {
			o.proved[name] = statement
			prefix := ""
			if o.loops > 1 {
				prefix = name + "_"
			}
			for _, part := range []struct{ name, proof string }{{"body", body}, {"exit", exit}} {
				o.parts.WriteString(prefix + part.name + " : G.L" + name[1:] + "_" + part.name + statement + "\n" + prefix + part.name + " " + names + " =\n    " + indent(part.proof, 4) + "\n\n")
			}
		}
		extra := " w q args o start"
		if o.calls > 0 {
			extra += " deps"
		}
		if !o.trivial("spec_pre") {
			extra += " requires"
		}
		body, exit = name+"_body", name+"_exit"
		if o.loops == 1 {
			body, exit = "body", "exit"
		}
		body, exit = "("+body+extra+")", "("+exit+extra+")"
	} else {
		body, exit = "(λ "+names+".\n    "+indent(body, 4)+")", "(λ "+names+".\n    "+indent(exit, 4)+")"
	}
	if isRange {
		return "ranges " + first + " " + start + "\n  " + indent(body, 2) + "\n  " + indent(exit, 2)
	}
	if !plain(o.body(name + "_test")) {
		return fields("initially", o.hole("initially"), "test", o.hole("test"), "body", body, "exit", exit)
	}
	return "loops " + first + bounded + " " + start + "\n  " + indent(body, 2) + "\n  " + indent(exit, 2)
}

// statement is the rest of the type of G.Loop1_body: the values that the loop
// gets from its surroundings.
func (o *outline) statement(name string, at place) (string, bool) {
	info := o.defs.loops[name]
	out := " q w args o"
	for _, v := range info.locals {
		if at.known[v] == "" {
			return "", false
		}
		out += " " + at.known[v]
	}
	if len(info.before) > 0 {
		values := make([]string, len(info.before))
		for i, v := range info.before {
			if at.known["s."+v] == "" {
				return "", false
			}
			values[i] = v + " = " + at.known["s."+v]
		}
		out += " (record (G.vars args) { " + strings.Join(values, "; ") + " })"
	}
	return out, info.outer
}

// vocabulary lists the names that an outline takes from the library.
var vocabulary = []struct{ module, names string }{
	{"goverify.GV.Cmd", "Calls"},
	{"goverify.GV.Expr", "Says"},
	{"goverify.GV.Permission", "readable writable"},
	{"goverify.GV.Proof", "after_store nothing nothing_asked nothing_lent unchanged"},
	{"goverify.GV.Sound", "Conditions Start"},
	{"goverify.GV.Steps", "below computed continues finishes goes_on index loops places ranges reads reads_own stores"},
	{"goverify.GV.World", "Shares World"},
}

func importing(proof, key string) string {
	used := map[string]bool{}
	for _, id := range identifier.FindAllString(proof, -1) {
		root, _, _ := strings.Cut(id, ".")
		used[root] = true
	}
	used["computed"] = used["goes_on"] || used["continues"] || used["ranges"] || used["loops"]
	out := ""
	for _, x := range vocabulary {
		var names []string
		for _, name := range strings.Fields(x.names) {
			if used[name] {
				names = append(names, name)
			}
		}
		if len(names) > 0 {
			out += "from " + x.module + " use " + strings.Join(names, ", ") + "\n"
		}
	}
	for _, x := range imports {
		if len(x.names) == 1 && used[x.names] {
			out += "use " + x.module + " as " + x.names + "\n"
		}
	}
	return out + "use goverify.Generated." + key + " as G\n"
}
