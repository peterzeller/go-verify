package antt

import (
	"cmp"
	"fmt"
	"regexp"
	"slices"
	"strconv"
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
	next  string            // the number of the next object, if world is ""
	held  string            // proves what the function holds, or ""
	extra string            // the loop whose own permissions held includes
	known map[string]string // the values of variables `s.x` and locals `v1`
	index []position        // the range loops around it
	facts []string          // what is known, for the search
	valid string            // proves W.Valid of the world, or ""
	safe  string            // the kind of the holes for safety, or empty for safe
	sync  synced
	tasks gathering
}

func (p place) nextID() string {
	if p.world != "" {
		return p.world + ".next"
	}
	return p.next
}

// Hole is what an outline leaves open: a kind, such as ensures, and the facts
// that are in scope there.
type Hole struct {
	Name, Kind string
	Facts      []string
	Why        string // the search left it open
	key        string // proves the values of the fields that order a mutex
}

// position is the element that a range loop is at.
type position struct{ slice, count, name string }

// after follows a path when a command ends in C.next, C.brk, C.cont or C.ret.
type after func(end string, at place) string

type outline struct {
	defs  *definitions
	holes map[string]int
	open  []Hole
	names map[string]int
	paths int
	steps int
	calls int
	loops int  // outer loops
	part  bool // inside the proof of a named loop
	// For a function that other goroutines can see: the places of the callees
	// in deps, and how many there are before the mutexes
	program *ir.Program
	meets   map[string]int // the position in deps of the contract of a helper that runs alone
	duties  map[string]int // and of one that locks a mutex, or that a goroutine runs
	busy    int
	proved  map[string]string // the statements of the named loops
	parts   strings.Builder   // their proofs
}

// A proof for more paths or commands than this is easier to read with lemmas
// that the author chooses, such as one for what follows an `if`.
const (
	maxPaths = 10
	maxSteps = 400
)

// Outline starts a user's proof file for the program with the given key.
func Outline(p *ir.Program, key string) string {
	proof, _, defs := outlined(p)
	return importing(proof, defs.generated(key), guard.Ptr(p).Concurrent) + "\n" + proof
}

func outlined(p *ir.Program) (string, []Hole, *definitions) {
	_, defs := module(p)
	o := &outline{defs: defs, holes: map[string]int{}, names: map[string]int{}, proved: map[string]string{}, calls: len(guard.Ptr(p).Helpers), program: p, meets: map[string]int{}, duties: map[string]int{}}
	for _, l := range defs.loops {
		if l.outer {
			o.loops++
		}
	}
	start := place{world: "w", held: "(unchanged start)", known: map[string]string{}, facts: []string{"start.writes", "can_read start", "start.reads", "start.apart", "reads_old start", "writes_old start"}, valid: "start.valid"}
	start.learn(defs.theorems...)
	if o.none("spec_keeps") && o.none("spec_takes") {
		start.held = "nothing"
	} else if !o.none("spec_takes") {
		start.extra = "spec"
	}
	for _, v := range defs.vars {
		start.set("s."+v.name, o.text(v.value, start))
	}
	known, binding := start.facts, ""
	if !o.trivial("spec_pre") {
		start.learn("requires")
	}
	if p.Concurrent {
		for id, c := range p.Helpers {
			// The order in which concurrent prints them
			if c.Concurrent || slices.Contains(started(p.Body), id) {
				o.duties[strconv.Itoa(id)] = o.busy
				o.busy++
			}
			if !c.Concurrent && calls(p.Body, id) {
				o.meets[strconv.Itoa(id)] = o.busy
				o.busy++
			}
		}
		start.sync.on = true
		o.learnSync(o.body("spec_pre"), "requires", &start)
		if o.gathers() {
			binding = o.startGathering(&start)
		}
	}
	goal := binding + o.command(defs.bodies["body"], start, func(end string, at place) string { return o.hole("unreachable", at) })
	defined := o.defined(defs.bodies["spec_pre"], place{facts: known}, "defined")
	proof := ""
	if o.parts.Len() > 0 {
		params := "(w : World) (q : Shares) (args : G.Args) (o : Calls) (start : Start G.spec q w args)"
		if p.Concurrent {
			params += "\n    (deps : G.deps o)"
		} else if o.calls > 0 {
			params += "\n    (deps : G.deps w args o)"
		}
		if !o.trivial("spec_pre") {
			params += "\n    (requires : Says (G.spec_pre w args))"
		}
		proof = "mod _ " + params + " where\n" + shifted(o.parts.String()) + "\n"
	}
	proof += "pub conditions : Conditions G.program\nconditions w q args o start deps =\n    (" + indent(defined, 5) + ", λ requires.\n      " + indent(goal, 6) + ")\n"
	return proof, o.open, defs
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

func (o *outline) hole(kind string, at place) string {
	o.holes[kind]++
	name := kind
	if n := o.holes[kind]; n > 1 {
		name += strconv.Itoa(n)
	}
	o.open = append(o.open, Hole{Name: name, Kind: kind, Facts: slices.Clone(at.facts), key: o.frozenKey(kind, at)})
	return "?" + name
}

// learn adds a fact on this path only.
func (p *place) learn(facts ...string) { p.facts = append(slices.Clip(p.facts), facts...) }

// fresh names something that the proof binds.
func (o *outline) fresh(name string) string {
	o.names[name]++
	if n := o.names[name]; n > 1 {
		return fmt.Sprintf("%s%d", name, n)
	}
	return name
}

var paths = regexp.MustCompile(`[\pL_][\pL\pN_]*(\.[\pL\pN_]+)*`)

// usesLocal reports whether a term names something that a step of the proof
// binds, such as the result of a call. A declaration of its own can't use it.
func (o *outline) usesLocal(term string) bool {
	for _, path := range paths.FindAllString(term, -1) {
		name, _, _ := strings.Cut(path, ".")
		if o.names[name] > 0 || o.names[strings.TrimRight(name, "0123456789")] > 1 {
			return true
		}
	}
	return false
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
var bound_ = regexp.MustCompile(`^(v|x|i|obj|items|from|text|last|longer)[0-9]+$`)

// value is what a plain expression computes to.
func (o *outline) value(e term, at place) string {
	switch e.head {
	case "E.pure":
		return o.text(e.args[0], at)
	case "E.guard":
		return o.text(e.args[1], at)
	}
	return ""
}

// plain mirrors E.plain: the expression can't fail, by its shape alone.
func (d *definitions) plain(e term) bool {
	if strings.HasPrefix(e.head, "E.pure") { // it may name its type
		return true
	}
	if body, ok := d.values[e.head]; ok {
		return d.plain(body)
	}
	switch e.head {
	case "E.bind":
		_, rest := open(e.args[1])
		return d.plain(e.args[0]) && d.plain(rest)
	case "E.lift1":
		return d.plain(e.args[1])
	case "E.lift2":
		return d.plain(e.args[1]) && d.plain(e.args[2])
	case "E.branch":
		return d.plain(e.args[1]) && d.plain(e.args[2])
	case "E.both", "E.either":
		return d.plain(e.args[0]) && d.plain(e.args[1])
	}
	return false
}

// safety proves what V.vc asks of an expression, as E.checked lists it.
func (o *outline) safety(e term, at place) []string {
	if body, ok := o.defs.values[e.head]; ok {
		return o.safety(body, at)
	}
	switch {
	case o.defs.plain(e):
		return nil
	case e.head == "E.lift1":
		return o.safety(e.args[1], at)
	case e.head == "E.lift2":
		return append(o.safety(e.args[1], at), o.safety(e.args[2], at)...)
	case e.head == "E.both" || e.head == "E.either":
		first := o.safety(e.args[0], at)
		if o.defs.plain(e.args[1]) {
			return first
		}
		return append(first, o.unsafe(at)) // only if the first operand asks for it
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
	return []string{o.unsafe(at)}
}

func (o *outline) unsafe(at place) string { return o.hole(cmp.Or(at.safe, "safe"), at) }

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
	case o.gathers() && o.none(name):
		return "(holds_back start " + o.along(at) + ")"
	case o.none("spec_keeps") && o.none("spec_takes") && o.none(name):
		return "nothing"
	case at.held != "" && (at.extra == "" && o.none(name) || at.extra == name && o.text(o.body(name), place{}) != ""):
		return at.held
	}
	return o.permission(at)
}

// permission proves an A.Held or A.Lent, one field at a time.
func (o *outline) permission(at place) string {
	if at.valid != "" && at.valid != "start.valid" {
		at.learn("exists " + at.valid)
	}
	return "(record { apart = " + o.hole("apart", at) + "; full = " + o.hole("full", at) + "; part = " + o.hole("part", at) + " })"
}

// moves reports whether the borrows depend on the heap.
func (o *outline) moves() bool {
	return slices.Contains(identifier.FindAllString(flat(o.defs.bodies["spec_keeps"]), -1), "now")
}

// defined proves E.Defined of a fact, and says what E.Says asks for. Each
// clause gets a hole of its own.
func (o *outline) defined(f term, at place, kind string) string {
	switch f.head {
	case "E.that", "E.all_", "E.one_":
		return "tt"
	case "E.also", "E.implies":
		first := o.defined(f.args[0], at, kind)
		given := o.fresh("given")
		at.learn(given)
		rest := o.defined(f.args[1], at, kind)
		if !mentions(rest, given) && !strings.Contains(rest, "?") {
			given = "_"
		}
		return "(" + first + ", λ " + given + ". " + rest + ")"
	case "E.when":
		when := o.fresh("when")
		at.learn(when)
		return "λ " + when + ". " + o.defined(f.args[1], at, kind)
	case "E.each", "E.some_":
		return o.below(f, at, func(body term, at place) string { return o.defined(body, at, kind) })
	case "E.every":
		return o.every(f, at, func(body term, at place) string { return o.defined(body, at, kind) })
	case "E.need":
		_, body := open(f.args[1])
		rest := o.defined(body, at, kind)
		return tuple(append(o.checks(f.args[0], at, kind), rest)...)
	}
	out := ""
	if o.defs.unfold(f, func(body term) { out = o.defined(body, at, kind) }) {
		return out
	}
	return o.hole(kind, at)
}

func (o *outline) says(f term, at place, kind string) string {
	if isTrivial(f) {
		return "tt"
	}
	if f.head == "E.that" && at.sync.on {
		if proof := o.knownFact(f.args[0], at); proof != "" {
			return proof
		}
	}
	switch f.head {
	case "E.also":
		return tuple(o.says(f.args[0], at, kind), o.says(f.args[1], at, kind))
	case "E.implies":
		defined := ""
		if !o.defs.sure(f.args[0]) {
			defined = o.defined(f.args[0], at, "defined")
		}
		given := o.fresh("given")
		at.learn(given)
		says := "λ " + given + ". " + o.says(f.args[1], at, kind)
		if defined != "" {
			return "(" + defined + ", " + says + ")"
		}
		return says
	case "E.when":
		when := o.fresh("when")
		at.learn(when)
		return "λ " + when + ". " + o.says(f.args[1], at, kind)
	case "E.each":
		return o.below(f, at, func(body term, at place) string { return o.says(body, at, kind) })
	case "E.every":
		return o.every(f, at, func(body term, at place) string { return o.says(body, at, kind) })
	case "E.need":
		_, body := open(f.args[1])
		rest := o.says(body, at, kind)
		return tuple(append(o.checks(f.args[0], at, "defined"), rest)...)
	}
	out := ""
	if o.defs.unfold(f, func(body term) { out = o.says(body, at, kind) }) {
		return out
	}
	return o.hole(kind, at)
}

// checks is safety for an expression of a contract.
func (o *outline) checks(e term, at place, kind string) []string {
	if o.defs.plain(e) {
		return nil
	}
	return o.safety(e, place{facts: at.facts, safe: kind}) // no loop is known to be at the element
}

// tuple nests pairs to the right and keeps short ones on a line.
func tuple(parts ...string) string {
	rest := parts[len(parts)-1]
	for _, p := range slices.Backward(parts[:len(parts)-1]) {
		pair := "(" + p + ", " + rest + ")"
		if len(pair) > 70 || strings.Contains(pair, "\n") {
			pair = "(" + p + ",\n" + rest + ")"
		}
		rest = pair
	}
	return rest
}

func (o *outline) below(f term, at place, prove func(term, place) string) string {
	_, body := open(f.args[1])
	i := o.fresh("i")
	less := i + "<n"
	at.learn(less)
	return "λ " + i + " " + less + ". " + prove(body, at)
}

func (o *outline) every(f term, at place, prove func(term, place) string) string {
	_, body := open(f.args[1])
	return "λ " + o.fresh("x") + ". " + prove(body, at)
}

// sure mirrors E.sure.
func (d *definitions) sure(f term) bool {
	switch f.head {
	case "E.that", "E.all_", "E.one_":
		return true
	case "E.need":
		_, body := open(f.args[1])
		return d.plain(f.args[0]) && d.sure(body)
	case "E.also", "E.implies":
		return d.sure(f.args[0]) && d.sure(f.args[1])
	case "E.when":
		return d.sure(f.args[1])
	}
	out := false
	d.unfold(f, func(body term) { out = d.sure(body) })
	return out
}

// argument puts a proof in parentheses where an application needs them.
func argument(proof string) string {
	if strings.HasPrefix(proof, "λ") {
		return "(" + proof + ")"
	}
	return proof
}

func mentions(proof, name string) bool {
	return slices.Contains(identifier.FindAllString(proof, -1), name)
}

// command proves V.vc of a command.
func (o *outline) command(c term, at place, next after) string {
	if o.steps++; o.steps > maxSteps {
		return o.hole("rest", at)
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
			return join(o.hole("branch", at), safe...)
		}
		yes, no := o.fresh("yes"), o.fresh("no")
		then, otherwise := at, at
		then.learn(yes)
		otherwise.learn(no)
		return join(fields("then", "λ "+yes+". "+o.command(c.args[1], then, next), "otherwise", "λ "+no+". "+o.command(c.args[2], otherwise, next)), safe...)
	case "C.store":
		return o.store(c, at, next)
	case "C.alloc":
		id, rest := open(c.args[1])
		at.set(id, "")
		if next := at.nextID(); next != "" {
			at.set(id, next)
			at.next = "(suc " + next + ")"
		}
		along := at.tasks.along
		tracked := o.gathers() && along != "" && at.tasks.valid == at.valid
		at.world, at.held, at.valid = "", "", "(valid_new "+at.valid+")"
		if !tracked {
			return o.command(rest, at, next)
		}
		all := o.fresh("all")
		at.tasks.along, at.tasks.valid = all, at.valid
		at.learn("not_task " + all)
		return "let " + all + " = along_alloc " + along + " _ in\n" + o.command(rest, at, next)
	case "C.call":
		return o.call(c, at, next)
	case "C.sync":
		return o.sync(c.args[0], at, next)
	case "C.act":
		return o.act(c, at, next)
	case "U.start_task":
		return o.startTask(c, at, next)
	case "U.wait_all":
		return o.waitTasks(at, next)
	case "C.check":
		_, e := open(c.args[1])
		_, a := open(c.args[2])
		says, lent := "tt", "nothing_asked"
		if !isTrivial(e) {
			says = o.says(e, at, "assert")
		}
		if a.head != noAccess.head {
			lent = o.permission(at)
		}
		return "(" + says + ", " + lent + ",\n" + next("C.next", at) + ")"
	case "C.ret":
		_, e := open(c.args[0])
		safe, ensures := o.safety(e, at), "λ _ _. tt"
		if !o.trivial("spec_post") {
			after := at
			after.learn("can")
			ensures = "λ back can.\n    " + indent(o.says(o.body("spec_post"), after, "ensures"), 4)
		}
		if o.program.Concurrent {
			if !o.trivial("spec_post") {
				after := at
				after.learn("can")
				after.set("result", o.value(e, at))
				ensures = "λ back can.\n    " + indent(o.says(o.body("spec_post"), after, "ensures"), 4)
			}
			return join(o.ends(ensures, o.value(e, at), at), safe...)
		}
		return join("finishes "+o.holds("spec_gives", at)+" "+ensures, safe...)
	case "C.append":
		return o.append(c, at, next)
	case "C.extend":
		return o.extend(c, at, next)
	case "C.copy":
		return o.copy(c, at, next)
	case "C.fresh":
		return o.convert(c, at, next)
	case "C.visit":
		return o.visit(c, at, next)
	case "C.reject":
		return o.hole("unreachable", at)
	}
	if name, _, ok := strings.Cut(strings.TrimPrefix(c.head, "("), " "); ok && o.defs.bodies[name].head != "" {
		return o.loop(name, at, next)
	}
	return o.hole("rest", at)
}

// append uses the theorem that covers both the copy and the write in place. It
// asks for the whole backing of the slice.
func (o *outline) append(c term, at place, next after) string {
	v, rest := open(c.args[6])
	can := "(record { fits = " + o.hole("safe", at) + "; small = " + o.hole("safe", at) + "; owned = " + o.hole("full", at) + " })"
	result, now, longer := o.fresh("r"), o.fresh("later"), o.fresh("longer")
	valid := at.valid
	at.set(v, result)
	at.world, at.held, at.valid = now, "", longer+".valid"
	at.learn(longer+".size", longer+".last", longer+".others", longer+".room", longer+".solid", longer+".full", longer+".source",
		longer+".frame.heap", longer+".frame.own", longer+".frame.next")
	return "appending _ _ _ _ _ _ _ " + valid + " " + can + "\n  λ " + result + " " + now + " " + longer + ". " + indent(o.command(rest, at, next), 2)
}

// extend does the same for several elements. It hands out each element of a
// short list.
func (o *outline) extend(c term, at place, next after) string {
	v, rest := open(c.args[7])
	can := "(record { fits = " + o.hole("safe", at) + "; small = " + o.hole("safe", at) + "; owned = " + o.hole("full", at) + " })"
	result, now, longer := o.fresh("r"), o.fresh("later"), o.fresh("longer")
	valid := at.valid
	at.set(v, result)
	at.world, at.held, at.valid = now, "", longer+".valid"
	at.learn(longer+".size", longer+".others", longer+".room", longer+".place", longer+".moved", longer+".untouched", longer+".solid", longer+".full", longer+".source",
		longer+".frame.heap", longer+".frame.own", longer+".frame.next")
	if n, err := strconv.Atoi(c.args[5].head); err == nil && n <= 8 {
		for i := range n {
			at.learn("(" + longer + ".added " + strconv.Itoa(i) + " omega)")
		}
	} else {
		at.learn(longer + ".added")
	}
	return "extending _ _ _ _ _ _ _ _ " + valid + " " + can + "\n  λ " + result + " " + now + " " + longer + ". " + indent(o.command(rest, at, next), 2)
}

// copy writes to the first elements of a slice.
func (o *outline) copy(c term, at place, next after) string {
	v, rest := open(c.args[4])
	slice, count, from := o.text(c.args[1], at), o.text(c.args[2], at), ""
	if c.args[2].head == "W.Slice.size" {
		if from = o.text(c.args[2].args[0], at); from != "" {
			count = from + ".size"
		}
	}
	owned := ""
	if slice != "" && at.extra == "" && at.held != "" && at.world != "" && o.borrowed(position{slice: slice}, at) == "A.writing" {
		i, h := o.fresh("i"), o.fresh("h")
		owned = "(λ " + i + " " + h + ". writable " + slice + " " + at.held + " " + i + " (omega " + h + "))"
	} else {
		owned = o.hole("writable", at)
	}
	now, copied := o.fresh("later"), o.fresh("copied")
	valid, result := at.valid, ""
	if slice != "" && count != "" {
		result = "(word (min " + slice + ".size " + count + "))"
	}
	at.set(v, result)
	at.world, at.valid = now, copied+".valid"
	if at.held != "" && at.held != "nothing" {
		if o.moves() {
			at.held = ""
		} else {
			at.held = "(after_copy " + copied + " " + at.held + ")"
		}
	}
	at.learn(copied+".copied", copied+".others", "elsewhere "+copied, copied+".own", copied+".next")
	if from != "" && slice != "" {
		at.learn("shorter " + slice + " " + from)
	} else if text := o.text(c.args[2], at); c.args[2].head == "W.count" && slice != "" && text != "" {
		at.learn("shorter_text " + slice + " " + o.text(c.args[2].args[0], at))
	}
	return "copies _ _ _ _ _ " + valid + " " + owned + "\n  λ " + now + " " + copied + ". " + indent(o.command(rest, at, next), 2)
}

// convert is for []byte(s), which allocates.
func (o *outline) convert(c term, at place, next after) string {
	v, rest := open(c.args[6])
	safe, result, now, made := o.hole("safe", at), o.fresh("r"), o.fresh("later"), o.fresh("made")
	valid := at.valid
	at.set(v, result)
	at.world, at.held, at.valid = now, "", made+".valid"
	at.learn(made+".solid", made+".size", made+".added", made+".new", made+".full", made+".source", made+".frame.heap", made+".frame.own", made+".frame.next")
	return "building _ _ _ _ _ _ _ " + valid + " omega " + safe + "\n  λ " + result + " " + now + " " + made + ". " + indent(o.command(rest, at, next), 2)
}

// visit is for a loop over a map.
func (o *outline) visit(c term, at place, next after) string {
	v, rest := open(c.args[3])
	safe, result, now, visits := o.hole("safe", at), o.fresh("order"), o.fresh("later"), o.fresh("visits")
	valid := at.valid
	at.set(v, result)
	at.world, at.held, at.valid = now, "", visits+".valid"
	at.learn(visits+".same", visits+".kept", visits+".own", visits+".heap", visits+".frame.next")
	return "visiting _ _ _ _ " + valid + " " + safe + "\n  λ " + result + " " + now + " " + visits + ". " + indent(o.command(rest, at, next), 2)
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
		owned = o.hole("writable", at)
	}
	at.world, at.next = "", at.nextID()
	if at.tasks.along != "" {
		at.tasks.along = "(along_store " + at.tasks.along + " _ _)"
	}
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
	if o.program.Concurrent {
		meets = o.dep(o.meets[id])
	} else if o.calls > 1 {
		meets += "." + id
	}
	limited, measure := c.args[1].head == "C.below", ""
	callee := "helper" + id
	if limited {
		callee, measure = c.args[1].args[0].head, c.args[1].args[1].head
	}
	lent := "nothing_lent"
	if !o.none(callee+"_keeps") || !o.none(callee+"_takes") {
		lent = o.permission(at)
	}
	requires := "λ _ _. tt"
	if limited || !o.trivial(callee+"_pre") {
		before := at
		before.learn("can")
		pre := o.body(callee + "_pre")
		if limited { // the measure gets smaller
			that := func(relation string, args ...term) term { return app("E.that", app(relation, args...)) }
			pre = app("E.also", pre, app("E.need", o.body(measure), lambda("next",
				app("E.also", that("Z.◌≤◌", atom("Z.𝟘"), atom("next")), that("Z.◌<◌", atom("next"), atom("limit"))))))
		}
		requires = "λ lent can.\n    " + indent(o.says(pre, before, "requires"), 4)
	}
	result, now, returned := o.fresh("r"), o.fresh("later"), o.fresh("returned")
	along, world := "", at.world
	if at.tasks.along != "" {
		along = o.along(at)
	}
	at.set(v, result)
	at.world, at.held, at.valid = now, "", returned+".valid"
	if at.sync.on {
		agrees := at.sync.agrees
		at.moved(now, returned)
		at.sync.growth[len(at.sync.growth)-1] = "(same_locks " + returned + ".frame.locks)"
		at.sync.agrees = "(held_still " + returned + ".frame.held " + orSame(agrees) + ")"
	}
	at.learn(returned+".ensures", returned+".frame.heap", returned+".frame.own", returned+".frame.next", returned+".gains.full", returned+".gains.part",
		returned+".gains.pos", returned+".gains.source", returned+".apart")
	binding := ""
	if along != "" && !strings.Contains(along, "?") {
		all := o.fresh("all")
		binding = "\nlet " + all + " = along_call " + along + " " + returned + ".frame " + returned + ".valid (λ l e. " + o.hole("spared", at) + ") (λ t e. " + o.hole("spared", at) + ") in\n"
		o.stepped(&at, all, taskStep{along: along, world: world, growth: "(same_locks " + returned + ".frame.locks)"})
	}
	return join(fields("meets", meets, "lent", lent, "requires", requires,
		"then", "λ "+result+" "+now+" _ _ "+returned+". "+binding+o.command(rest, at, next)), safe...)
}

// loop proves the conditions of a loop. The body and the exit of an outer
// loop become declarations, which antt caches one by one.
func (o *outline) loop(name string, at place, next after) string {
	info, c := o.defs.loops[name], o.defs.bodies[name]
	statement, named := o.statement(name, at)
	if named { // the declarations know nothing else of what comes before
		at.facts = slices.DeleteFunc(slices.Clone(at.facts), func(f string) bool {
			return f != "requires" && !slices.Contains(o.defs.theorems, f) && !strings.HasPrefix(f, "start.") && !strings.HasSuffix(f, " start")
		})
	}
	if old, ok := o.proved[name]; ok && (!named || old != statement) {
		return o.hole("loop", at) // the other path gets here with other values
	}
	// A later loop is part of the exit of this one, among the declarations.
	extra := " w q args o start"
	if o.calls > 0 || o.program.Concurrent {
		extra += " deps"
	}
	if !o.trivial("spec_pre") {
		extra += " requires"
	}
	if o.part {
		extra = ""
	}
	isRange := c.head == "C.range"
	now, u, here, test := o.fresh("now"), o.fresh("u"), o.fresh("here"), o.fresh("test")

	invariantTerm, stated, facts := o.body(name+"_invariant"), here+".invariant", []string{here + ".invariant"}
	if isRange { // the first part is the bound of the counter
		stated += ".1"
	}
	before, steady := at.sync, stated+".0"
	if o.program.Concurrent { // the next one is about mutexes
		invariantTerm, stated = invariantTerm.args[1], stated+".1"
		facts = []string{stated}
		if isRange {
			facts = append(facts, here+".invariant.0")
		}
	}
	inside := place{valid: here + ".valid", world: now, held: here + ".owned", known: at.known, index: at.index, facts: slices.Concat(at.facts, facts, []string{here + ".owned.full", "held_read start " + here + ".owned", test})}
	if !o.none(name + "_holds") {
		inside.extra = name + "_holds"
	}
	for _, v := range info.changed {
		inside.set("s."+v, u+"."+v)
	}
	if o.program.Concurrent {
		inside.sync = before.inLoop(steady)
		o.learnSync(invariantTerm, stated, &inside)
	}
	if at, ok := sameKeys(invariantTerm); ok && c.args[1].head == "W.count" {
		inside.learn("listed " + stated + at)
		inside.learn("key_there " + stated + at + " _ " + u + "." + info.counter + " (below " + test + ")")
		inside.learn("not_nil " + stated + at + " _ " + u + "." + info.counter + " (below " + test + ")")
	}
	outside := inside
	all := ""
	if o.gathers() {
		inside.held = ""
		inside.facts = slices.DeleteFunc(inside.facts, func(f string) bool { return strings.Contains(f, here+".owned") })
		all = o.learnTasks(invariantTerm, stated, &inside)
		outside = inside
	}
	invariant := func(when string, at place) string {
		if o.trivial(name + "_invariant") {
			return "tt"
		}
		return argument(o.says(o.body(name+"_invariant"), at, "invariant_"+when))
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
		bounded = " " + o.hole("bounded_start", at)
	}
	at.sync.steady = "record { held = λ _. refl; locks = λ _ _ known. known }"
	start := invariant("start", at)
	again := func(at place) string {
		at.sync.steady = at.sync.steadySince(before)
		held := o.holds(name+"_holds", at)
		if isRange {
			return "goes_on " + less + " " + held + " " + invariant("next", at)
		}
		return "continues " + held + " " + o.hole("bounded_next", at) + " " + o.hole("decreases", at) + " " + invariant("next", at)
	}
	part := o.part
	o.part = part || named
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
	exit := all + next("C.next", outside)
	o.part = part
	names := now + " " + u + " " + here + " " + test
	body = binding + all + body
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
		body, exit = name+"_body", name+"_exit"
		if o.loops == 1 {
			body, exit = "body", "exit"
		}
		if extra != "" {
			body, exit = "("+body+extra+")", "("+exit+extra+")"
		}
	} else {
		body, exit = "(λ "+names+".\n    "+indent(body, 4)+")", "(λ "+names+".\n    "+indent(exit, 4)+")"
	}
	if isRange {
		return "ranges " + first + " " + start + "\n  " + indent(body, 2) + "\n  " + indent(exit, 2)
	}
	if !o.defs.plain(o.body(name + "_test")) {
		return fields("initially", o.hole("initially", at), "test", o.hole("test", at), "body", body, "exit", exit)
	}
	return "loops " + first + bounded + " " + start + "\n  " + indent(body, 2) + "\n  " + indent(exit, 2)
}

// sameKeys finds the part of an invariant that says which keys a loop over a
// map visits.
func sameKeys(t term) (string, bool) {
	switch {
	case t.head == "E.also":
		for i, x := range t.args {
			if at, ok := sameKeys(x); ok {
				return "." + strconv.Itoa(i) + at, true
			}
		}
	case t.head == "E.need":
		// It is the first one: others come from the contract.
		if _, fact := open(t.args[1]); fact.head == "E.that" && fact.args[0].head == "K.SameSet" {
			return ".1", true
		}
	}
	return "", false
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
	return out, info.outer && !o.usesLocal(out)
}

// vocabulary lists the names that an outline takes from the library.
var vocabulary = []struct{ module, names string }{
	{"goverify.GV.Append", "appending extending"},
	{"goverify.GV.Auto", "arrays constants keyed literals machine maps routine written"},
	{"goverify.GV.Copy", "after_copy building copies elsewhere shorter shorter_text"},
	{"goverify.GV.Visit", "key_there listed not_nil visited visiting"},
	{"goverify.GV.Collect", "collections or_comm"},
	{"goverify.GV.Facts", "dec_enc eqb_nat"},
	{"goverify.GV.Locks", "frozen_is"},
	{"goverify.GV.LockSteps", "below_by can_wait held_again held_still held_through holds_last locked_more more not_in returned_last same_locks settled_less settled_more settled_none settled_still under_less under_more under_none under_still unlocked unlocked_last"},
	{"goverify.GV.Gather", "all_back along_alloc along_call along_given along_locked along_start along_store along_task before done_before done_call done_new holds_back lends not_task settled_start starts_one task_waits under_start waits_along"},
	{"goverify.GV.Interface", "it_holds"},
	{"goverify.GV.Maps", "lookup"},
	{"goverify.GV.Parts", "parts placed"},
	{"goverify.GV.Wrap", "equal_words products wrap"},
	{"goverify.GV.Cmd", "Calls"},
	{"goverify.GV.Expr", "Says"},
	{"goverify.GV.Permission", "readable writable"},
	{"goverify.GV.Proof", "after_store can_read exists held_read nothing nothing_asked nothing_lent reads_old unchanged writes_old"},
	{"goverify.GV.Recursion", "smaller_is"},
	{"goverify.GV.Solve", "auto item_other item_same nil_empty sizes text_len_is words"},
	{"goverify.GV.Sound", "Conditions Start valid_new"},
	{"goverify.GV.Steps", "below computed continues finishes goes_on index loops places ranges reads reads_own stores"},
	{"std.Bool", "Bool false true"},
	{"std.Path", "ap refl ◌∙◌"},
	{"goverify.GV.World", "at_index Shares World bits_ext capacity len lit text_len to_int without word"},
	{"Prim.Native.Nat", "min"},
}

// generated imports the program and the definitions of its contract.
func (d *definitions) generated(key string) string {
	if g := d.given; g != nil {
		return g.importing() + strings.TrimSuffix(d.uses(), "\n") + "use goverify.Generated." + key + g.names() + " as G\n\n" + g.section(key)
	}
	return strings.TrimSuffix(d.uses(), "\n") + "use goverify.Generated." + key + " as G\n"
}

func importing(proof, generated string, concurrent bool) string {
	used := map[string]bool{}
	for _, id := range identifier.FindAllString(proof, -1) {
		root, _, _ := strings.Cut(id, ".")
		used[root] = true
	}
	used["computed"] = used["goes_on"] || used["continues"] || used["ranges"] || used["loops"]
	used["◌∙◌"] = strings.Contains(proof, "∙")
	out := ""
	if concurrent {
		used["Conditions"] = false
		out = "from goverify.GV.Goroutine use Conditions\n"
	}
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
	generated, section, _ := strings.Cut(generated, "\n\n")
	if section != "" {
		for _, id := range identifier.FindAllString(section, -1) {
			root, _, _ := strings.Cut(id, ".")
			used[root] = true
		}
		generated, section = generated+"\n", "\n"+section
	}
	for line := range strings.Lines(generated) {
		if _, name, _ := strings.Cut(strings.TrimSpace(line), " as "); used[name] || name == "G" {
			out += line
		}
	}
	return out + section
}
