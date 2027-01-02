package antt

import (
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

// The steps of the outline for a function with a wait group. Each world on a
// path has a proof of U.Along, which says what the function still has while its
// tasks run. The place also remembers the tasks since the last fact that the
// contract states with after(...), so that it can say what each one promised.

// gathered is that part of a place.
type gathering struct {
	along string     // proves U.Along, or is empty
	valid string     // place.valid of the world that along is about
	steps []taskStep // what happened since the facts in after
	after []string   // proofs of U.After
}

// taskStep is a started task or a call.
type taskStep struct {
	along  string // proves U.Along before the step
	run    string // what starts_one says about the task, or ""
	world  string // the world before a call, or "" if it has no short name
	growth string
}

func (o *outline) gathers() bool { return o.program.Contract.Gathers }

// tasksVar is the variable with the list of the tasks.
func (o *outline) tasksVar() string {
	return "s." + o.defs.vars[slices.IndexFunc(o.program.Vars, func(v ir.Variable) bool { return v.Tasks })].name
}

// along proves U.Along for the current world.
func (o *outline) along(at place) string {
	if at.tasks.along != "" && at.tasks.valid == at.valid {
		return at.tasks.along
	}
	return o.hole("along", at)
}

// honest is the place in deps of the promises of the tasks.
func (o *outline) honest() string { return o.dep(o.busy + len(o.program.Mutexes)) }

// startGathering is what a function with a wait group knows at its start. It
// returns the line of the proof that names it.
func (o *outline) startGathering(at *place) string {
	all := o.fresh("all")
	at.tasks = gathering{along: all, valid: at.valid}
	at.held = "" // the tasks have a part of it
	at.learn("not_task " + all)
	return "let " + all + " = along_start {c = G.spec} start requires.0 in\n"
}

// stepped replaces the proof of U.Along after a step that led to the world at
// the place.
func (o *outline) stepped(at *place, along string, step taskStep) {
	at.tasks.along, at.tasks.valid = along, at.valid
	at.tasks.steps = append(slices.Clip(at.tasks.steps), step)
	at.learn("not_task " + along)
}

// keepsTasks follows a step of other goroutines that is no task. The proof step
// says how the shares changed. It returns the line that names the new proof.
func (o *outline) keepsTasks(at *place, before place, step string) string {
	if !o.gathers() || before.tasks.along == "" || before.tasks.valid != before.valid {
		return ""
	}
	growth := at.sync.growth[len(at.sync.growth)-1]
	all := o.fresh("all")
	spared := func(none bool, binders string) string {
		if none {
			return "(λ " + binders + ". absurd cc)"
		}
		return "(λ " + binders + ". " + o.hole("spared", before) + ")"
	}
	mine := spared(o.none("spec_keeps"), "l e")
	proof := ""
	switch step {
	case "locked":
		proof = "along_locked " + before.tasks.along + " " + strings.TrimSuffix(growth, ".locks") + " " + mine
	case "given":
		proof = "along_given " + before.tasks.along + " " + strings.TrimSuffix(growth, ".locks") + " " + mine + " " + spared(before.known[o.tasksVar()] == "[]", "t e")
	}
	o.stepped(at, all, taskStep{along: before.tasks.along, world: before.world, growth: growth})
	return "\nlet " + all + " = " + proof + " in\n"
}

// startTask follows wg.Go(f).
func (o *outline) startTask(c term, at place, next after) string {
	id := c.args[1].head
	_, e := open(c.args[4])
	safe, callee := o.safety(e, at), "helper"+id
	along := o.along(at)
	if strings.Contains(along, "?") {
		return join(o.hole("rest", at), safe...)
	}
	task := o.hole("task", at)
	if o.none(callee+"_takes") && o.none(callee+"_gives") {
		task = "(lends (" + o.lending(id, along, o.passed(e, at), at) + ") " + along + ".valid)"
	}
	now, run, all := o.fresh("now"), o.fresh("run"), o.fresh("all")
	only := o.hole("only", at)
	steps := "starts_one {ps = G.promises} " + o.honest() + " " + along + ".open_ " + along + ".valid " + along + ".next\n  " + indent(task, 2)
	list := o.tasksVar()
	before, tasks, agrees := at.nextID(), at.known[list], orSame(at.sync.agrees)
	at.moved(now, run)
	at.sync.agrees = "(held_still " + run + ".held " + agrees + ")"
	at.set(list, "")
	if before != "" && tasks != "" {
		at.set(list, "("+before+" ∷ "+tasks+")")
	}
	o.stepped(&at, all, taskStep{along: along, run: run, growth: run + ".locks"})
	at.learn(run+".own", run+".heap", run+".next")
	return join(steps+"\n  λ "+now+" lent due "+run+".\n  let "+all+" = along_task "+along+" "+run+" (λ l r n. "+only+") in\n  "+indent(next("C.next", at), 2), safe...)
}

// lending proves that the function may lend a task its memory.
func (o *outline) lending(id, along string, args map[string]string, at place) string {
	callee := "helper" + id
	depth := strconv.Itoa(o.program.Helpers[mustID(id)].Depth)
	promise := slices.Index(tasks(o.program.Body), mustID(id))
	inside := at.inCallee(args)
	inside.world, inside.held = "", ""
	same, stays := "λ _ _. refl", "λ _ _ _ _. refl"
	if o.moving(callee + "_keeps") {
		same, stays = o.hole("region", inside), o.hole("region", inside)
	}
	outside := "λ _ _. refl"
	if at.known[o.tasksVar()] != "[]" {
		outside = o.hole("outside", at)
	}
	first := inside
	now, kept := o.fresh("now"), o.fresh("first")
	first.sync.growth, first.sync.task = append(slices.Clip(at.sync.growth), kept+".locks"), kept
	first.learn(kept+".heap", kept+".own")
	after := inside
	after.learn("z.old", "z.new", "z.lent", "z.shows", "z.owns", "done_")
	after.set("result", "tt")
	return fields("meets", o.dep(o.duties[id]), "told", o.honest()+strings.Repeat(".1", promise)+".0", "order", "before "+depth+" requires.0 omega",
		"apart", o.hole("apart", at), "full", o.hole("full", at), "part", o.hole("part", at), "outside", outside,
		"same_", same, "stays", stays,
		"requires", "λ "+now+" "+kept+". "+o.says(o.body(callee+"_pre"), first, "requires"),
		"ensures", "λ old now v v' z done_. "+o.says(o.body(callee+"_post"), after, "promised"))
}

func mustID(id string) int {
	n, err := strconv.Atoi(id)
	if err != nil {
		panic(err)
	}
	return n
}

// waitTasks follows wg.Wait().
func (o *outline) waitTasks(at place, next after) string {
	along := o.along(at)
	if strings.Contains(along, "?") {
		return o.hole("rest", at)
	}
	fixed := "(λ _ _ _. refl)"
	if o.moving("spec_keeps") {
		fixed = o.hole("region", at)
	}
	end, waited, all := o.fresh("end"), o.fresh("waited"), o.fresh("whole")
	lets, facts := o.promised(at, end, waited+".locks", waited+".finished")
	agrees := orSame(at.sync.agrees)
	if len(at.sync.steps) > 0 {
		agrees = o.hole("held", at) // it can't wait while it holds another mutex
	}
	at.moved(end, waited)
	at.sync.agrees = "(held_still " + waited + ".held " + agrees + ")"
	o.stepped(&at, all, taskStep{})
	at.tasks.steps, at.tasks.after = nil, nil
	at.set(o.tasksVar(), "[]")
	at.learn(facts...)
	at.learn(waited+".own", waited+".heap", waited+".next")
	return "waits_along G.spec_duty args G.group " + o.honest() + " start requires.0 " + along + " " + agrees + " refl " + fixed +
		"\n  λ " + end + " " + waited + " " + all + ".\n  " + indent(lets+next("C.next", at), 2)
}

// promised lists what holds in a world v in which all tasks are done that run
// at the place. The proofs grows and finished connect v to it.
func (o *outline) promised(at place, v, grows, finished string) (string, []string) {
	lets := ""
	var facts []string
	for i, step := range slices.Backward(at.tasks.steps) {
		last := i == 0 && len(at.tasks.after) == 0
		if step.run == "" {
			if step.world == "" {
				return lets, facts
			}
			finished = "(done_call {ps = G.promises} {w = " + step.world + "} " + step.along + ".open_ " + step.growth + " " + finished + ")"
		} else {
			new := o.fresh("new")
			lets += "let " + new + " = done_new " + step.run + " {v = " + v + "} (λ _ _ _ k. k) " + finished + " in\n"
			facts = append(facts, new)
			finished = "(done_before " + step.run + " " + step.along + ".open_ " + finished + ")"
		}
		if !last {
			grows = "(more " + step.growth + " " + grows + ")"
		}
	}
	for _, proof := range at.tasks.after {
		earlier := o.fresh("earlier")
		lets += "let " + earlier + " = " + proof + " " + v + " " + grows + " " + finished + " in\n"
		facts = append(facts, earlier)
	}
	return lets, facts
}

// learnTasks takes what a loop invariant says about the tasks. These facts
// replace what was known before the loop. It returns the line of the proof that
// names the first one.
func (o *outline) learnTasks(f term, proof string, at *place) string {
	at.tasks = gathering{}
	binding := ""
	o.conjuncts(f, proof, func(f term, proof string) {
		if f.head != "E.that" {
			return
		}
		switch f.args[0].head {
		case "U.Along":
			all := o.fresh("all")
			binding = "let " + all + " = " + proof + " in\n"
			at.tasks.along, at.tasks.valid = all, at.valid
			at.learn("not_task " + all)
		case "U.After":
			at.tasks.after = append(at.tasks.after, proof)
		case "U.Owns":
			at.learn(proof+".full", proof+".part")
		}
	})
	return binding
}

// taskFact proves a fact of a contract about the tasks, or is empty.
func (o *outline) taskFact(f term, at place) string {
	switch f.head {
	case "U.Along":
		return o.along(at)
	case "U.Owns":
		outside := "λ _ _. refl"
		if at.known[o.tasksVar()] != "[]" {
			outside = o.hole("outside", at)
		}
		return fields("apart", o.hole("apart", at), "full", o.hole("full", at), "part", o.hole("part", at), "outside", outside)
	case "U.Returns_":
		return o.hole("returns", at)
	case "U.After":
		v, grows, done := o.fresh("v"), o.fresh("grows"), o.fresh("done")
		lets, facts := o.promised(at, v, grows, done)
		_, body := open(f.args[3])
		at.learn(facts...)
		at.world, at.held = "", ""
		return "λ " + v + " " + grows + " " + done + ".\n" + lets + o.says(body, at, "after")
	}
	return ""
}
