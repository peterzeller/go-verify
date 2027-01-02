package antt

import (
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// taskGroup prints what the steps of a wait group need: where the program
// keeps the list of its tasks, and what each function promises that it starts.
func taskGroup(b *strings.Builder, defs *definitions, p *ir.Program) {
	at := slices.IndexFunc(p.Vars, func(v ir.Variable) bool { return v.Tasks })
	if at < 0 {
		return
	}
	name := fieldName(guard.At(p.Vars, at).Name)
	define(b, "group", "U.Place Vars", atom("record {\n    get = λ s. s."+name+"; set = λ ts s. record s { "+name+
		" = ts };\n    got = λ _ _. refl; same_ = λ _. refl; twice = λ _ _ _. refl }"))
	promises := atom("[]")
	for _, id := range slices.Backward(tasks(p.Body)) {
		n := strconv.Itoa(id)
		argumentMemory(b, defs, guard.At(p.Helpers, id), "mem"+n, "Args"+n)
		promises = app("◌∷◌", app("U.promise", atom(n), atom("mem"+n), dutyOf(p, id)), promises)
	}
	define(b, "promises", "U.Promises", promises)
}

// tasks lists the functions that a wait group waits for, each one once.
func tasks(c ir.Cmd) []int {
	guard.Depth()
	if x, ok := c.(ir.StartTask); ok {
		return []int{x.ID}
	}
	var out []int
	_, inside := ir.Parts(c)
	for _, c := range inside {
		for _, id := range tasks(c) {
			if !slices.Contains(out, id) {
				out = append(out, id)
			}
		}
	}
	return out
}

// argumentMemory encodes the arguments of a task as one value, since the world
// keeps those of all tasks.
func argumentMemory(b *strings.Builder, defs *definitions, c *ir.Contract, name, args string) {
	params := c.Signature.Params()
	if params.Len() == 0 {
		define(b, name, "W.Mem "+args, atom("W.mem_unit"))
		return
	}
	mem, fields, pack, unpack := atom("W.mem_unit"), atom("W.One"), atom("tt"), make([]string, params.Len())
	for i := params.Len() - 1; i >= 0; i-- {
		t := params.At(i).Type()
		mem, fields = app("W.mem_pair", defs.encoding(t), mem), app("W.Pair", defs.dataType(t), fields)
		pack = app("W.cons", selectField(atom("a"), 0), pack)
		pack.args[0] = atom("a." + inputName(c, i))
		unpack[i] = inputName(c, i) + " = " + flat(selectField(atom("x"), i))
	}
	define(b, name+"_fields", "W.Mem "+flat(fields), mem)
	define(b, name, "W.Mem "+args, atom("record {\n    enc = λ a. "+name+"_fields.enc "+flat(pack)+
		";\n    dec = λ v. let x = "+name+"_fields.dec v in record { "+strings.Join(unpack, "; ")+
		" };\n    dec-enc = λ a. ap (λ x. record { "+strings.Join(unpack, "; ")+" }) ("+name+"_fields.dec-enc "+flat(pack)+") }"))
}

func (m commands) startTask(x ir.StartTask) term {
	depth := atom(strconv.Itoa(guard.At(m.program.Helpers, x.ID).Depth))
	start := m.argumentsFor(x.ID, x.Args, func(typ string, args term) term {
		return app("E.pure {A = "+typ+" × ℕ}", atom("("+flat(args)+", "+flat(app("U.rank_of", depth))+")"))
	})
	n := strconv.Itoa(x.ID)
	return app("U.start_task", atom("group"), atom(n), dutyOf(m.program, x.ID), atom("mem"+n), inBody(start))
}

// gathered is a formula in the body of a function with a wait group. Its
// permissions become a fact: the function has this memory now, while its tasks
// may have the rest.
func (m commands) gathered(v ir.Value) term {
	f := m.fact(v)
	if a := m.access(v); a.head != noAccess.head {
		f = also(that(app("U.Owns", m.tasks(), a, atom("now"))), f)
	}
	return f
}

// tasks is the list of the tasks that the function can wait for.
func (p printer) tasks() term {
	return p.variable(ir.Var(slices.IndexFunc(p.vars, func(v ir.Variable) bool { return v.Tasks })))
}

// afterTasks says what holds as soon as the tasks are done, in any world where
// they kept their promises.
func (p printer) afterTasks(x ir.AfterTasks) term {
	f := p.fact(x.X)
	if !isTrivial(f) {
		f = that(app("U.After", atom("promises"), p.tasks(), atom("now.locks"), lambda("now", f)))
	}
	if a := p.access(x.X); a.head != noAccess.head {
		f = also(that(app("U.Returns_", p.tasks(), a, atom("now"))), f)
	}
	return f
}
