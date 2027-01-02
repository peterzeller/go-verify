package antt

import (
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

// The steps of the outline that other goroutines can see. The place on a path
// knows which mutexes are shared, and describes those that the function holds
// by what it did since the start, such as `same m a || w.held m`.

// synced is that part of a place.
type synced struct {
	shared []sharedMutex
	growth []string // the steps after which other mutexes can be shared
	// The mutexes that the function holds are those of the start, as changed by
	// the steps. The proof agrees says so, or is empty if they are the same terms.
	steps  []heldStep
	agrees string
	// What the contract says: proofs that the function holds nothing, or can
	// wait for a location, and that it holds one.
	none        string
	waits, held map[string]string
	exists      map[string]string // proves that pointers are not nil
	on          bool              // a fact is about mutexes that the place knows
	steady      string            // proves L.Steady for the next loop test
	task        string            // what the task knows that the place is about
}

type sharedMutex struct {
	name, root, at string
	proof          string
	raw            string // the proof with the arguments from when it was shared
	known          int    // the number of steps before the proof
}

type heldStep struct {
	lock bool
	at   string
	free string // proves that the function didn't hold it before
	full string // proves that it owns what the mutex protects
}

// about matches the facts about values, and protects those that the proof of
// an invariant needs as well. The others only slow the search down.
var (
	about    = regexp.MustCompile(`^(requires|(yes|no|when|given|can)\d*)$|\.(inv|ensures|invariant)$`)
	protects = regexp.MustCompile(`^locked\d*\.(full|before|own|heap)$|^later\d*\.heap$|^agrees\d*\.heap$|^done\d*\.(full|frame\.heap)$`)
)

const agreed = "(λ _. refl)"

// orSame is the proof that the same mutexes are held as at the start, if
// nothing else is known.
func orSame(agrees string) string {
	if agrees == "" {
		return agreed
	}
	return agrees
}

// learnSync takes what a fact says about mutexes, where proof shows the fact.
func (o *outline) learnSync(f term, proof string, at *place) {
	o.conjuncts(f, proof, func(f term, proof string) {
		if f.head != "E.that" {
			return
		}
		fact := f.args[0]
		if k, ok := o.sharedTerm(fact, *at); ok {
			k.proof, k.known = proof, len(at.sync.growth)
			at.sync.shared = append(slices.Clip(at.sync.shared), k)
		}
		switch {
		case fact.head == "◌≡◌" && fact.args[0].head == "W.Ref.nil" && fact.args[1].head == "false":
			if root := o.text(fact.args[0].args[0], *at); root != "" {
				at.sync.exists = with(at.sync.exists, root, proof)
			}
		case fact.head == "L.Holds_none":
			at.sync.none = proof
		case fact.head == "L.Waits_for":
			if l := o.text(fact.args[1], *at); l != "" {
				at.sync.waits = with(at.sync.waits, l, proof)
			}
		case fact.head == "◌≡◌" && strings.HasSuffix(fact.args[0].head, ".held"):
			if l := o.text(fact.args[0].args[0], *at); l != "" {
				at.sync.held = with(at.sync.held, l, proof)
			}
		}
	})
}

func with(m map[string]string, k, v string) map[string]string {
	out := map[string]string{k: v}
	for k, v := range m {
		if out[k] == "" {
			out[k] = v
		}
	}
	return out
}

// conjuncts visits the parts of a conjunction with their proofs.
func (o *outline) conjuncts(f term, proof string, do func(f term, proof string)) {
	do(f, proof)
	switch {
	case f.head == "E.also":
		o.conjuncts(f.args[0], proof+".0", do)
		o.conjuncts(f.args[1], proof+".1", do)
	case f.head == "E.need" && o.defs.plain(f.args[0]):
		_, body := open(f.args[1])
		o.conjuncts(body, proof, do)
	}
}

// sharedTerm recognizes the fact that a mutex is shared.
func (o *outline) sharedTerm(f term, at place) (sharedMutex, bool) {
	if name, ok := strings.CutSuffix(f.head, "_shared"); ok && strings.HasPrefix(name, "mutex_") {
		root := o.text(f.args[1], at)
		return sharedMutex{name: name, root: root, at: o.location(name, root)}, root != ""
	}
	if f.head == "L.Known" && f.args[1].head == "W.at" {
		name := strings.TrimSuffix(f.args[2].head, "_kind")
		root := o.text(f.args[1].args[0], at)
		return sharedMutex{name: name, root: root, at: "(W.at " + root + " 0)"}, root != ""
	}
	return sharedMutex{}, false
}

func (o *outline) location(name, root string) string {
	return "(W.at " + root + " " + o.defs.mutexes[name].at + ")"
}

func (o *outline) find(name, root string, at place) (sharedMutex, bool) {
	i := slices.IndexFunc(at.sync.shared, func(k sharedMutex) bool { return k.name == name && k.root == root })
	if i < 0 || root == "" {
		return sharedMutex{}, false
	}
	return at.sync.shared[i], true
}

// since proves which mutexes are still shared after the first n steps.
func (s synced) since(n int) string {
	out := ""
	for _, g := range slices.Backward(s.growth[n:]) {
		if out == "" {
			out = g
		} else {
			out = "(more " + g + " " + out + ")"
		}
	}
	return out
}

// sharedNow proves the fact that the contract would state here.
func (o *outline) sharedNow(k sharedMutex, at place) string {
	grows := at.sync.since(k.known)
	switch {
	case grows == "":
		return k.proof
	case o.defs.mutexes[k.name].field:
		return "(G." + k.name + "_stays " + grows + " " + k.proof + ")"
	}
	return "(" + grows + " _ _ " + k.proof + ")"
}

// knownNow proves it with the arguments that the function saw first.
func (s synced) knownNow(k sharedMutex) string {
	if grows := s.since(k.known); grows != "" {
		return "(" + grows + " _ _ " + k.proof + ")"
	}
	return k.proof
}

// frozenKey proves the values of the fields that order the mutex published
// last, or is empty.
func (o *outline) frozenKey(kind string, at place) string {
	if !slices.Contains([]string{"ensures", "requires", "assert"}, kind) {
		return ""
	}
	for _, k := range slices.Backward(at.sync.shared) {
		if o.defs.mutexes[k.name].keys > 0 && k.raw != "" {
			k.proof = k.raw // only the proof from the publication says what the keys are
			return "(frozen_is " + at.sync.knownNow(k) + ")"
		}
	}
	return ""
}

// settled proves that nothing about the mutexes that the function holds can
// change.
func (o *outline) settled(at place) string {
	s, out := at.sync, ""
	if s.none != "" {
		out = "(settled_none " + s.none + ")"
	} else if o.gathers() {
		if out = "(settled_start requires.0)"; s.since(0) != "" {
			out = "(settled_still " + s.since(0) + " " + out + ")"
		}
	} else {
		for _, l := range slices.Sorted(maps.Keys(s.waits)) {
			if out = s.waits[l] + ".settled"; s.since(0) != "" {
				out = "(settled_still " + s.since(0) + " " + out + ")"
			}
			break
		}
	}
	for _, step := range s.steps {
		i := slices.IndexFunc(s.shared, func(k sharedMutex) bool { return k.at == step.at })
		if out == "" || step.lock && i < 0 {
			return o.hole("settled", at)
		}
		if step.lock {
			out = "(settled_more " + s.knownNow(s.shared[i]) + " " + out + ")"
		} else {
			out = "(settled_less " + out + ")"
		}
	}
	if out == "" {
		return o.hole("settled", at)
	}
	return out
}

// under proves that every mutex that the function holds comes after k.
func (o *outline) under(k sharedMutex, at place) string {
	s, out := at.sync, ""
	switch waits := s.waits[k.at]; {
	case s.none != "":
		out = "(under_none " + s.none + ")"
	case o.gathers():
		grows := s.since(0)
		if grows == "" {
			grows = "(λ _ _ e. e)"
		}
		out = "(under_start requires.0 " + s.knownNow(k) + " " + grows + " omega)"
	case waits == "" || k.known > 0:
		return o.hole("order", at)
	default:
		if out = waits + ".under"; s.since(0) != "" {
			out = "(under_still " + k.proof + " " + s.since(0) + " " + waits + ".settled " + out + ")"
		}
	}
	for _, step := range s.steps {
		if !step.lock {
			out = "(under_less " + out + ")"
			continue
		}
		i := slices.IndexFunc(s.shared, func(k sharedMutex) bool { return k.at == step.at })
		if i < 0 {
			return o.hole("order", at)
		}
		order := at
		order.facts = slices.DeleteFunc(slices.Clone(at.facts), func(f string) bool { return !about.MatchString(f) })
		out = "(under_more " + s.knownNow(k) + " " + s.knownNow(s.shared[i]) + " " + o.hole("order", order) + " " + out + ")"
	}
	return out
}

// knownFact proves a fact about mutexes that a callee or the end needs.
func (o *outline) knownFact(f term, at place) string {
	s := at.sync
	if o.gathers() {
		if proof := o.taskFact(f, at); proof != "" {
			return proof
		}
	}
	if k, ok := o.sharedTerm(f, at); ok {
		if k, ok := o.find(k.name, k.root, at); ok {
			return o.sharedNow(k, at)
		}
		return ""
	}
	switch {
	case f.head == "L.Steady":
		return s.steady
	case f.head == "L.Holds_none" && s.none != "" && len(s.steps) == 0:
		if s.agrees == "" {
			return s.none
		}
		return "(λ m. " + s.agrees + " m ∙ " + s.none + " m)"
	case f.head == "L.Waits_for":
		l := o.text(f.args[1], at)
		if i := slices.IndexFunc(s.shared, func(k sharedMutex) bool { return k.at == l }); i >= 0 {
			if s.task != "" {
				return "(task_waits " + s.task + " " + s.knownNow(s.shared[i]) + " omega)"
			}
			if s.waits[l] != "" && s.agrees == "" && len(s.growth) == 0 {
				return s.waits[l]
			}
			return "(can_wait " + orSame(s.agrees) + " " + o.settled(at) + " " + o.under(s.shared[i], at) + ")"
		}
	case f.head == "◌≡◌" && strings.HasSuffix(f.args[0].head, ".held"):
		return o.holding(o.text(f.args[0].args[0], at), at)
	case f.head == "◌≡◌" && f.args[0].head == "W.Ref.nil" && f.args[1].head == "false":
		return o.exists(o.text(f.args[0].args[0], at), at)
	}
	return ""
}

func (o *outline) exists(root string, at place) string {
	if strings.HasPrefix(root, "(W.new ") {
		return "refl"
	}
	return at.sync.exists[root]
}

// holding proves that the function holds the mutex at l.
func (o *outline) holding(l string, at place) string {
	s := at.sync
	if n := len(s.steps); n > 0 && s.steps[n-1].lock && s.steps[n-1].at == l {
		return "(holds_last " + orSame(s.agrees) + ")"
	} else if n == 0 && s.held[l] != "" {
		if s.agrees == "" {
			return s.held[l]
		}
		return "(" + s.agrees + " _ ∙ " + s.held[l] + ")"
	}
	return ""
}

func (o *outline) orHole(proof, kind string, at place) string {
	if proof == "" {
		return o.hole(kind, at)
	}
	return proof
}

// moved forgets who owns what before a step of other goroutines.
func (p *place) moved(now, step string) {
	p.sync.growth = append(slices.Clip(p.sync.growth), step+".locks")
	p.world, p.held, p.valid = now, "", step+".valid"
	p.sync.steps = slices.Clone(p.sync.steps)
	for i := range p.sync.steps {
		p.sync.steps[i].full = ""
	}
}

// target is the mutex that a command names.
func (o *outline) target(c term, at place) (string, sharedMutex, bool) {
	name := c.args[2].head
	_, e := open(c.args[3])
	for e.head == "E.bind" {
		if e.args[0].head == "W.slot" {
			root := o.text(e.args[0].args[0], at)
			return name, sharedMutex{name: name, root: root, at: o.location(name, root)}, root != ""
		}
		v, rest := open(e.args[1])
		at.set(v, o.value(e.args[0], at))
		e = rest
	}
	return name, sharedMutex{}, false
}

func (o *outline) dep(i int) string { return "deps." + strconv.Itoa(i) }

// guards is the part of deps about a mutex.
func (o *outline) guards(name string) string {
	return o.dep(o.busy + slices.IndexFunc(o.program.Mutexes, func(d *ir.MutexDecl) bool { return mutexName(d) == name }))
}

func (o *outline) sync(c term, at place, next after) string {
	switch c.head {
	case "C.spawn":
		return o.spawn(c, at, next)
	case "C.share":
		return o.share(c, at, next)
	}
	name, k, ok := o.target(c, at)
	if ok {
		k, ok = o.find(name, k.root, at)
	}
	if !ok {
		return o.hole("rest", at)
	}
	parts := []string{"guards", o.guards(name), "rank", "_", "shared", o.sharedNow(k, at)}
	entry := at
	now := o.fresh("now")
	if c.head == "C.lock" {
		under, agrees := o.under(k, at), orSame(at.sync.agrees)
		locked := o.fresh("locked")
		step := heldStep{lock: true, at: k.at, free: "(not_in " + at.sync.knownNow(k) + " " + under + ")"}
		if strings.Contains(under, "?") {
			step.free = ""
		}
		parts = append(parts, "order", "below_by "+agrees+" "+o.sharedNow(k, at)+" "+under)
		at.moved(now, locked)
		if at.sync.agrees == "" {
			at.sync.agrees = locked + ".held"
		} else {
			at.sync.agrees = "(locked_more " + locked + ".held " + at.sync.agrees + ")"
		}
		step.full = locked + ".full"
		at.sync.steps = append(at.sync.steps, step)
		at.learn(locked+".inv", locked+".full", locked+".own", locked+".before", locked+".heap", locked+".next")
		kept := o.keepsTasks(&at, entry, "locked")
		return join(fields(append(parts, "then", "λ "+now+" "+locked+". "+kept+next("C.next", at))...), o.orHole(o.exists(k.root, at), "safe", at))
	}
	later, before := o.fresh("later"), at.sync
	last, full := len(before.steps)-1, ""
	if last >= 0 && before.steps[last].lock && before.steps[last].at == k.at {
		full = before.steps[last].full
	}
	if o.follows(name) {
		full = "" // the function may have stored another pointer since
	}
	parts = append(parts, "held", o.orHole(o.holding(k.at, at), "held", at), "full", o.orHole(full, "full", at), "keeps", o.keeps(name, k.root, at))
	at.moved(now, later)
	if last >= 0 && before.steps[last].lock && before.steps[last].at == k.at {
		at.sync.agrees = "(unlocked_last " + later + ".held " + orSame(before.agrees) + " " + o.orHole(before.steps[last].free, "free", at) + ")"
		at.sync.steps = at.sync.steps[:last]
	} else {
		at.sync.agrees = "(unlocked " + later + ".held " + orSame(before.agrees) + ")"
		at.sync.steps = append(at.sync.steps, heldStep{at: k.at})
	}
	at.learn(later+".own", later+".heap", later+".next")
	kept := o.keepsTasks(&at, entry, "given")
	return join(fields(append(parts, "then", "λ "+now+" "+later+". "+kept+next("C.next", at))...), o.orHole(o.exists(k.root, at), "safe", at))
}

// follows reports whether the memory says what a mutex protects, such as the map
// that a variable holds.
func (o *outline) follows(name string) bool {
	return slices.Contains(identifier.FindAllString(flat(o.defs.mutexes[name].holds), -1), "now")
}

// keeps proves the invariant of a mutex for everyone who locks it later.
func (o *outline) keeps(name, root string, at place) string {
	d := o.defs.mutexes[name]
	region := "λ _. refl"
	if o.follows(name) {
		region = o.hole("region", at)
	}
	v, agrees := o.fresh("v"), o.fresh("agrees")
	at.facts = slices.DeleteFunc(slices.Clone(at.facts), func(f string) bool {
		return !about.MatchString(f) && !protects.MatchString(f) && (f != "start.writes" || o.none("spec_keeps") && o.none("spec_takes"))
	})
	at.learn(agrees+".full", agrees+".heap")
	at.world, at.held, at.safe = "", "", "readable"
	return "λ " + v + " " + agrees + ". record { region = " + region + ";\n  inv = " + indent(o.says(d.inv, at, "protected"), 2) + "; }"
}

func (o *outline) share(c term, at place, next after) string {
	name, k, ok := o.target(c, at)
	if !ok {
		return o.hole("rest", at)
	}
	now, later, known := o.fresh("now"), o.fresh("later"), o.fresh("known")
	parts := []string{"guards", o.guards(name), "full", o.hole("full", at), "apart", o.hole("apart", at), "keeps", o.keeps(name, k.root, at)}
	exists, entry := o.orHole(o.exists(k.root, at), "safe", at), at
	at.moved(now, later)
	at.sync.agrees = "(held_still " + later + ".held " + orSame(at.sync.agrees) + ")"
	k.proof, k.raw, k.known = known, known, len(at.sync.growth)
	at.sync.exists = with(at.sync.exists, k.root, exists)
	if o.defs.mutexes[name].field {
		k.proof = "(G." + name + "_made {locks = " + now + ".locks} refl " + known + ")"
	}
	at.sync.shared = append(slices.Clip(at.sync.shared), k)
	at.learn(later+".own", later+".heap", later+".next")
	_, e := open(c.args[3])
	kept := o.keepsTasks(&at, entry, "given")
	return join(fields(append(parts, "then", "λ "+now+" "+later+" "+known+". "+kept+next("C.next", at))...), append([]string{exists}, o.sharedValues(e, at)...)...)
}

// sharedValues are the checks of the values that a mutex keeps.
func (o *outline) sharedValues(e term, at place) []string {
	var out []string
	for e.head == "E.bind" {
		if e.args[0].head != "W.slot" {
			out = append(out, o.safety(e.args[0], at)...)
		}
		_, e = open(e.args[1])
	}
	return out
}

// passed are the arguments of a call by their names in the callee's contract.
func (o *outline) passed(e term, at place) map[string]string {
	out := map[string]string{}
	for e.head == "E.bind" {
		v, rest := open(e.args[1])
		at.set(v, o.value(e.args[0], at))
		e = rest
	}
	if len(e.args) == 1 {
		text, _, _ := strings.Cut(e.args[0].head, ", (U.rank_of ") // of a task
		text = strings.TrimSuffix(strings.TrimPrefix(strings.TrimPrefix(text, "("), "(record { "), " })")
		text = strings.TrimPrefix(text, "record { ")
		for _, part := range strings.Split(text, "; ") {
			if name, value, ok := strings.Cut(part, " = "); ok {
				out["args."+name] = o.text(atom(value), at)
			}
		}
	}
	return out
}

// inCallee is a place where the callee's parameters mean the arguments.
func (at place) inCallee(args map[string]string) place {
	for k, v := range args {
		if v == "" {
			v = "_" // has no name here
		}
		at.set(k, v)
	}
	at.sync.on = true
	return at
}

func (o *outline) spawn(c term, at place, next after) string {
	id := c.args[0].head
	_, e := open(c.args[2])
	args, safe, callee := o.passed(e, at), o.safety(e, at), "helper"+id
	lent, now, later, can := "nothing_lent", o.fresh("first"), o.fresh("before"), o.fresh("can")
	if !o.none(callee+"_keeps") || !o.none(callee+"_takes") {
		lent = o.permission(at)
	}
	inside := at
	inside.moved(now, later)
	inside.learn(can, later+".own", later+".heap")
	inside.sync.steps, inside.sync.agrees = nil, ""
	inside.sync.none = "(λ m. ap (λ f. f m) " + later + ".held)"
	inside = inside.inCallee(args)
	reads := "λ _. refl"
	if o.moving(callee+"_keeps") || o.moving(callee+"_takes") {
		reads = o.hole("region", inside)
	}
	apart := "(tt, tt, λ _. refl)"
	if lent != "nothing_lent" {
		apart = o.hole("apart", inside)
	}
	waits := fields("reads", reads, "writes", reads, "apart", apart, "pre", o.says(o.body(callee+"_pre"), inside, "requires"))
	after, started := o.fresh("now"), o.fresh("started")
	at.moved(after, started)
	at.sync.agrees = "(held_still " + started + ".held " + orSame(at.sync.agrees) + ")"
	at.learn(started+".own", started+".part", started+".heap", started+".next")
	return join(fields("meets", o.dep(o.duties[id]), "lent", lent, "requires", "λ lent "+now+" "+can+" "+later+". "+waits,
		"pays", "λ _ _ _. refl", "then", "λ "+after+" "+started+". "+next("C.next", at)), safe...)
}

func (o *outline) moving(name string) bool {
	return slices.Contains(identifier.FindAllString(flat(o.defs.bodies[name]), -1), "now")
}

// act is a call of a function that other goroutines can see.
func (o *outline) act(c term, at place, next after) string {
	id := c.args[0].head
	_, e := open(c.args[2])
	v, rest := open(c.args[3])
	args, safe, callee := o.passed(e, at), o.safety(e, at), "helper"+id
	lent := "nothing_lent"
	if !o.none(callee+"_keeps") || !o.none(callee+"_takes") {
		lent = o.permission(at)
	}
	requires := "λ _ _. tt"
	if !o.trivial(callee + "_pre") {
		before := at.inCallee(args)
		before.learn("can")
		requires = "λ lent can.\n    " + indent(o.says(o.body(callee+"_pre"), before, "requires"), 4)
	}
	result, now, done := o.fresh("r"), o.fresh("now"), o.fresh("done")
	agrees := at.sync.agrees
	at.set(v, result)
	at.moved(now, done)
	at.sync.growth[len(at.sync.growth)-1] = done + ".frame.locks"
	inside := at.inCallee(args)
	inside.set("result", result)
	o.learnSync(o.body(callee+"_post"), done+".ensures", &inside)
	at.sync.shared, at.sync.exists = inside.sync.shared, inside.sync.exists
	at.sync.agrees = o.owing(o.defs.owes[callee], inside, &at, done+".held", agrees)
	at.learn(done+".ensures", done+".full", done+".pos", done+".frame.heap", done+".frame.own", done+".frame.next", done+".apart")
	return join(fields("meets", o.dep(o.duties[id]), "lent", lent, "requires", requires,
		"then", "λ "+result+" "+now+" _ _ "+done+". "+o.command(rest, at, next)), safe...)
}

// owing changes the mutexes that the function holds by what a callee returned
// with or unlocked.
func (o *outline) owing(list []owed, inside place, at *place, held, agrees string) string {
	if len(list) == 0 {
		return synced{agrees: agrees}.still(held)
	}
	if len(list) == 1 {
		l, x := o.text(list[0].at, inside), list[0]
		n := len(at.sync.steps) - 1
		switch {
		case x.lock:
			at.sync.steps = append(at.sync.steps, heldStep{lock: true, at: l, full: ""})
			if agrees == "" {
				return held
			}
			return "(locked_more " + held + " " + agrees + ")"
		case n >= 0 && at.sync.steps[n].lock && at.sync.steps[n].at == l && at.sync.steps[n].free != "":
			free := at.sync.steps[n].free
			at.sync.steps = at.sync.steps[:n]
			return "(returned_last " + held + " " + orSame(agrees) + " " + free + ")"
		}
	}
	for _, x := range list {
		at.sync.steps = append(at.sync.steps, heldStep{lock: x.lock, at: o.text(x.at, inside)})
	}
	return o.hole("held", *at)
}

// ends proves what a function shows when it returns.
func (o *outline) ends(ensures, result string, at place) string {
	at.set("result", result)
	expected := o.defs.owes["spec"]
	same := len(expected) == len(at.sync.steps)
	for i, x := range expected {
		same = same && at.sync.steps[i].lock == x.lock && at.sync.steps[i].at == o.text(x.at, at)
	}
	pays := ""
	if same {
		pays = orSame(at.sync.agrees)
	}
	owned := ""
	switch {
	case !o.gathers():
		owned = o.holds("spec_gives", at)
	case at.known[o.tasksVar()] == "[]" && o.none("spec_gives"):
		owned = "all_back start " + o.along(at)
	default:
		owned = o.hole("owned", at)
	}
	return fields("owned", "λ _ _. "+owned, "ensures", ensures, "pays", o.orHole(pays, "pays", at))
}

// inLoop is what a loop's test, body and exit know of mutexes, if steady proves
// that L.Steady holds.
func (s synced) inLoop(steady string) synced {
	s.agrees = s.still(steady + ".held")
	s.growth = append(slices.Clip(s.growth), steady+".locks")
	s.steps = slices.Clone(s.steps)
	for i := range s.steps {
		s.steps[i].full = ""
	}
	return s
}

// still proves which mutexes the function holds after something that left them
// alone.
func (s synced) still(held string) string {
	if s.agrees == "" {
		return held
	}
	return "(held_through " + held + " " + s.agrees + ")"
}

// steadySince proves L.Steady at the end of an iteration, where before is the
// place before the loop. It is empty if the function holds other mutexes.
func (s synced) steadySince(before synced) string {
	same := slices.EqualFunc(s.steps, before.steps, func(a, b heldStep) bool { return a.lock == b.lock && a.at == b.at })
	if !same {
		return ""
	}
	held := orSame(s.agrees)
	if before.agrees != "" {
		held = "held_again " + held + " " + before.agrees
	}
	return "(record { held = " + held + "; locks = " + s.since(len(before.growth)) + " })"
}
