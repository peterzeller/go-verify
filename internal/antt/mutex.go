package antt

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A declaration of a mutex becomes a guard of the model: a function from its
// parameters to what the mutex protects. The mutex itself keeps the arguments,
// so that everyone who knows the mutex agrees on them. The definitions of
//
//	type Account struct {
//	    mu protects write(&balance) && balance >= 0
//	    mu ordered by id
//	}
//
// are mutex_Account'mu and the same name with _kind, _params, _mem, _rank, _at,
// _shared and _stays.

func mutexName(d *ir.MutexDecl) string {
	return "mutex_" + strings.ReplaceAll(guard.Ptr(d).Name, ".", "'")
}

// guarded is what the outline of a proof has to know about a mutex: the terms
// depend on the parameters p and the world now.
type guarded struct {
	holds, inv term
	field      bool
	keys       int
	at         string // the slot of the mutex in the object
}

// owed is a mutex that a function returns with, or unlocks for its caller.
type owed struct {
	lock bool
	at   term
}

// mutex defines a declaration once in each module.
func (d *definitions) mutex(decl *ir.MutexDecl) string {
	name := mutexName(decl)
	if d.taken[name] {
		return name
	}
	d.taken[name] = true
	params := decl.Params.Params()
	pack, mem := atom("W.One"), atom("W.mem_unit")
	for i := params.Len() - 1; i >= 0; i-- {
		t := params.At(i).Type()
		pack, mem = app("W.Pair", d.dataType(t), pack), app("W.mem_pair", d.encoding(t), mem)
	}
	define(d.out, name+"_params", "Type 0", pack)
	define(d.out, name+"_mem", "W.Mem "+name+"_params", mem)
	define(d.out, name+"_kind", "ℕ", atom(strconv.Itoa(decl.Kind)))

	p := printer{fresh: new(int), defs: d}
	for i := range params.Len() {
		p.terms = append(p.terms, selectField(atom("p"), i))
	}
	frozen := lambda("_", atom("false"))
	for i, key := range slices.Backward(decl.Keys) {
		place := app("W.at", p.terms[0], atom(strconv.Itoa(key)))
		if i == len(decl.Keys)-1 {
			frozen = app("W.same", place)
		} else {
			frozen = lambda("l", app("◌||◌", app("W.same", place, atom("l")), app(flat(frozen), atom("l"))))
		}
	}
	holds, inv := p.access(decl.Holds), p.fact(decl.Holds)
	if holds.head != "A.writing" && holds.head != "A.none" {
		// Several permissions never overlap, as in the contract of a function.
		define(d.out, name+"_holds", name+"_params → W.World → A.Access", lambda("p now", holds))
		inv = also(inv, that(app("A.Access.apart", app(name+"_holds", atom("p"), atom("now")))))
	}
	d.mutexes[name] = guarded{holds: holds, inv: inv, field: decl.IsField(), at: strconv.Itoa(max(decl.Field, 0)), keys: len(decl.Keys)}
	define(d.out, name, name+"_params → C.Guard", lambda("p", atom("record {\n    holds = "+
		flat(lambda("now", holds))+";\n    inv = "+flat(lambda("now", inv))+
		";\n    constant = "+flat(frozen)+" }")))
	rank := atom("9223372036854775807")
	if decl.Rank != nil {
		rank = app("Z.up", app("Z.◌-◌", app("Z.of_nat", rank), p.number(p.result(*decl.Rank), decl.Rank.Type)))
	}
	define(d.out, name+"_rank", name+"_params → ℕ", lambda("p", rank))
	if !decl.IsField() {
		return name
	}
	object := flat(d.dataType(params.At(0).Type()))
	lock := app("W.at", atom("a"), atom(strconv.Itoa(decl.Field)))
	define(d.out, name+"_at", "L.Mutexes → "+object+" → "+name+"_params", lambda("locks a",
		app("W.cons", atom("a"), app("W.rest", app("L.frozen", atom(name+"_mem"), atom("locks"), lock)))))
	at := app(name+"_at", atom("locks"), atom("a"))
	define(d.out, name+"_shared", "L.Mutexes → "+object+" → Type 0", lambda("locks a",
		app("L.Known", atom("locks"), lock, atom(name+"_kind"), atom(name+"_mem"), at, app(name+"_rank", at))))
	fmt.Fprintf(d.out, "pub %[1]s_stays : {known now : L.Mutexes} {a : %[2]s} → V.Grows known now → %[1]s_shared known a → %[1]s_shared now a\n"+
		"%[1]s_stays {a = a} = L.stays %[1]s_mem (λ p. W.cons a (W.rest p)) %[1]s_rank\n\n", name, object)
	fmt.Fprintf(d.out, "pub %[1]s_made : {locks : L.Mutexes} {a : %[2]s} {p : %[1]s_params} → W.cons a (W.rest p) ≡ p → L.Known locks (W.at a %[3]d) %[1]s_kind %[1]s_mem p (%[1]s_rank p) → %[1]s_shared locks a\n"+
		"%[1]s_made {locks = locks} {a = a} same_ h = P.made %[1]s_mem (λ p. W.cons a (W.rest p)) %[1]s_rank {l = W.at a %[3]d} {locks = locks} h same_\n\n", name, object, decl.Field)
	return name
}

// locks is the table of the shared mutexes in the current world.
func (p printer) locks() term { return atom(p.world().head + ".locks") }

// exists says that the object with a mutex isn't nil.
func exists(a term) term { return that(same(app("W.Ref.nil", a), atom("false"))) }

// sharedFact says that other goroutines can use a mutex, and with which
// arguments.
func (p printer) sharedFact(m ir.Mutex) term {
	name := p.defs.mutex(m.Decl)
	return p.need(p.value(m.Root), func(a term) term {
		if m.Decl.IsField() {
			return also(exists(a), that(app(name+"_shared", p.locks(), a)))
		}
		args := p.values(m.Args, func(args []term) term { return pack(args) })
		return also(exists(a), p.need(args, func(args term) term {
			return that(app("L.Known", p.locks(), app("W.at", a, atom("0")), atom(name+"_kind"), atom(name+"_mem"), args, app(name+"_rank", args)))
		}))
	})
}

func pack(args []term) term {
	out := atom("tt")
	for _, a := range slices.Backward(args) {
		out = app("W.cons", a, out)
	}
	return out
}

func (p printer) heldFact(m ir.Mutex) term {
	shared := p.sharedFact(m)
	if p.post {
		return shared // the debts of the function say the rest
	}
	return also(shared, p.atPlace(m.Place(), func(l term) term {
		return that(same(app(p.world().head+".held", l), atom("true")))
	}))
}

func (p printer) atPlace(at ir.MutexPlace, body func(l term) term) term {
	return p.need(p.value(at.Root), func(a term) term { return body(app("W.at", a, atom(strconv.Itoa(at.Field)))) })
}

func (p printer) waitFact(at ir.MutexPlace) term {
	return p.need(p.value(at.Root), func(a term) term {
		return also(exists(a), that(app("L.Waits_for", p.world(), app("W.at", a, atom(strconv.Itoa(at.Field))))))
	})
}

// frozen reads a field of an object from its mutex, where it never changes.
func (p printer) frozen(x ir.FrozenField) term {
	name := p.defs.mutex(x.Mutex.Decl)
	return p.bind(p.value(x.Mutex.Root), func(a term) term {
		if x.Known {
			return pure(selectField(app(name+"_at", p.locks(), a), x.Param))
		}
		l := atom(p.name("l"))
		return app("E.bind", app("W.slot", a, atom(strconv.Itoa(x.Mutex.Decl.Field))), lambda(l.head,
			app("E.guard", app("L.Of_kind", atom(name+"_kind"), app(p.locks().head, l)),
				selectField(app(name+"_at", p.locks(), a), x.Param))))
	})
}

// duty adds to a contract which mutexes the function has to unlock.
func duty(b *strings.Builder, defs *definitions, p *ir.Contract, name, args string) {
	fresh := 0
	var owes []owed
	at := func(m ir.Mutex, post bool) term {
		q := printer{inputs: p, fresh: &fresh, defs: defs, post: post}
		place := m.Place()
		if ir.DependsOnMemory(place.Root) {
			unsupported("held with a pointer that is stored in memory")
		}
		l := app("W.at", q.result(place.Root), atom(strconv.Itoa(place.Field)))
		owes = append(owes, owed{post, l})
		return app("W.same", atom("l"), l)
	}
	before, after := ir.HeldIn(p.Pre), ir.HeldIn(p.Post)
	debts := atom("L.keeps_debts")
	if len(before)+len(after) > 0 {
		out := app("before", atom("l"))
		for _, m := range before {
			out = app("◌&&◌", app("not", at(m, false)), out)
		}
		for _, m := range after {
			out = app("◌||◌", at(m, true), out)
		}
		debts = lambda("now args result before l", out)
	}
	defs.owes[name] = owes
	define(b, name+"_duty", "C.Duty "+args+" "+flat(defs.resultType(p)), atom("record { base = "+name+"; debts = "+flat(debts)+"; gathers = "+strconv.FormatBool(p.Gathers)+" }"))
}

// concurrent prints the parts of the program that differ if the function locks
// a mutex or starts a goroutine.
func concurrent(b *strings.Builder, defs *definitions, p *ir.Program, result string) {
	var deps []string
	for id, c := range p.Helpers {
		i := strconv.Itoa(id)
		if c.Concurrent || slices.Contains(started(p.Body), id) {
			deps = append(deps, "(o.duty _ _ "+i+" ≡ some "+flat(dutyOf(p, id))+")")
		}
		if !c.Concurrent && calls(p.Body, id) {
			deps = append(deps, "C.Meets o "+i+" "+flat(callee(p, id)))
		}
	}
	for _, d := range p.Mutexes {
		name := defs.mutex(d)
		deps = append(deps, "V.Guards o "+name+"_kind "+name+"_mem "+name)
	}
	if p.Contract.Gathers {
		deps = append(deps, "U.Honest promises o")
	}
	deps = append(deps, "L.No_more")
	define(b, "deps", "C.Calls → Type 1", atom("λ o. "+strings.Join(deps, " × ")))
	define(b, "program", "Y.Program Args "+result, atom("record {\n    spec = spec_duty;\n"+
		"    code = record { Vars = Vars; vars = vars; body = body };\n    deps = deps }"))
}

// dutyOf is the contract of a function that a program calls or starts as one
// that other goroutines can see.
func dutyOf(p *ir.Program, id int) term {
	if guard.At(p.Helpers, id).Concurrent {
		return atom("helper" + strconv.Itoa(id) + "_duty")
	}
	return atom("(L.quiet " + flat(callee(p, id)) + ")")
}

// started lists the functions that a command starts in goroutines.
func started(c ir.Cmd) []int {
	guard.Depth()
	switch x := c.(type) {
	case ir.Start:
		return []int{x.ID}
	case ir.StartTask:
		return []int{x.ID}
	}
	var out []int
	_, inside := ir.Parts(c)
	for _, c := range inside {
		out = append(out, started(c)...)
	}
	return out
}

func calls(c ir.Cmd, id int) bool {
	guard.Depth()
	if x, ok := c.(ir.Call); ok && x.ID == id {
		return true
	}
	_, inside := ir.Parts(c)
	return slices.ContainsFunc(inside, func(c ir.Cmd) bool { return calls(c, id) })
}

func (m commands) locking(x ir.Locking) term {
	d := guard.Ptr(x.Mutex.Decl)
	name := m.defs.mutex(d)
	op := map[ir.LockOp]string{ir.LockMutex: "C.lock", ir.UnlockMutex: "C.unlock", ir.ShareMutex: "C.share"}[x.Op]
	field := 0
	if d.IsField() {
		field = d.Field
	}
	at := m.bind(m.value(x.Mutex.Root), func(a term) term {
		l := atom(m.name("l"))
		finish := func(args term) term {
			if x.Op == ir.ShareMutex {
				return pure(atom("(" + flat(l) + ", " + flat(args) + ", " + flat(app(name+"_rank", args)) + ")"))
			}
			return pure(atom("(" + flat(l) + ", " + flat(args) + ")"))
		}
		var body term
		switch {
		case !d.IsField():
			body = m.bind(m.values(x.Mutex.Args, func(args []term) term { return pack(args) }), finish)
		case x.Op == ir.ShareMutex:
			st, _ := ir.StructOf(d.Struct)
			var read func(i int, args []term) term
			read = func(i int, args []term) term {
				if i == len(d.Keys) {
					return finish(pack(args))
				}
				key := d.Keys[i]
				return m.bind(app("W.load", m.defs.encoding(st.Field(key).Type()), atom("now"), a, atom(strconv.Itoa(key))),
					func(v term) term { return read(i+1, append(slices.Clip(args), v)) })
			}
			body = read(0, []term{a})
		default:
			body = finish(app(name+"_at", atom("now.locks"), a))
		}
		return app("E.bind", app("W.slot", a, atom(strconv.Itoa(field))), lambda(l.head, body))
	})
	return app("C.sync", app(op, atom(name+"_kind"), atom(name+"_mem"), atom(name), inBody(at)))
}

func (m commands) start(x ir.Start) term {
	return app("C.sync", app("C.spawn", atom(strconv.Itoa(x.ID)), dutyOf(m.program, x.ID), inBody(m.arguments(x.ID, x.Args))))
}
