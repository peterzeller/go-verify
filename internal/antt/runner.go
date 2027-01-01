package antt

import (
	"fmt"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Links supplies the bodies of the callees for differential tests. A proof
// knows a callee only by its contract.
type Links []Linked

type Linked struct {
	Program *ir.Program
	Helpers Links
}

// undecided stands for a statement that no program can test.
var undecided = app("E.every", atom("W.One"), lambda("_", trivial))

// sampled is the fact v, or undecided in a program that is run.
func (p printer) sampled(v ir.Value) term {
	if p.testing && !ir.Executable(v) {
		return undecided
	}
	return p.fact(v)
}

// Runnable prints the modules that run a program: its Module without what
// can't be tested, those of its callees, and for each of them how to run it.
// Observe in the module "run_"+name answers requests of the test command.
func Runnable(p *ir.Program, links Links, name string) map[string]string {
	modules := map[string]string{}
	runnable(modules, p, links, name, false)
	return modules
}

func runnable(modules map[string]string, p *ir.Program, links Links, name string, linked bool) {
	guard.Depth()
	p = guard.Ptr(p)
	if guard.Ptr(p).Interfaces != nil {
		guard.Reject("the model can't run a program that relies on an interface contract")
	}
	text, defs := moduleFor(p, true, linked, "")
	modules[name] = text
	maps.Copy(modules, Modules(defs.used))
	var b strings.Builder
	fresh := &definitions{out: &b, names: map[string]string{}, taken: map[string]bool{}}
	uses := ""
	for i := range links {
		helper := name + "_" + strconv.Itoa(i)
		runnable(modules, links[i].Program, links[i].Helpers, helper, true)
		uses += fmt.Sprintf("use goverify.Generated.run_%s as H%d\n", helper, i)
		contract := guard.Ptr(links[i].Program).Contract
		params := contract.Signature.Params()
		fields := make([]string, params.Len())
		for j := range fields {
			fields[j] = inputName(contract, j) + " = x." + inputName(contract, j)
		}
		args := "(record { " + strings.Join(fields, "; ") + " })"
		if len(fields) == 0 {
			args = "tt"
		}
		fmt.Fprintf(&b, "instance pub call%[1]d : X.Callee %[1]d G.Args%[1]d %[2]s\ncall%[1]d = record { go = λ n b w x. H%[1]d.go n b w %[3]s }\n\n", i, flat(fresh.resultType(contract)), args)
	}
	result := flat(fresh.resultType(p.Contract))
	if linked {
		fmt.Fprintf(&b, "abbrev pub go : ℕ → ℕ → W.World → G.Args → X.Try (X.Called %s)\nunfolding C.append C.copy C.extend C.fresh C.visit\n"+
			"go n b w x = X.returned (X.run n b 0 none (G.body w x) (B.plan B.found) w (G.vars x))\n", result)
	} else {
		sig := p.Contract.Signature
		inputs, written := atom("B.unit"), "[]"
		to, from := make([]string, sig.Params().Len()), "tt"
		rest := "x"
		for i := range sig.Params().Len() {
			to[i] = inputName(p.Contract, i) + " = " + rest + ".0"
			rest += ".1"
		}
		for i := sig.Params().Len() - 1; i >= 0; i-- {
			t, field := sig.Params().At(i).Type(), "x."+inputName(p.Contract, i)
			c := fresh.codec(t)
			inputs = app("B.pair", c, inputs)
			from = "(" + field + ", " + from + ")"
			if p.WritesInput(i) {
				written = "W.joined (B.Codec.write " + flat(c) + " i w " + field + ") (" + written + ")"
			}
		}
		if len(to) > 0 {
			inputs = app("B.like", atom("(λ x. record { "+strings.Join(to, "; ")+" })"), atom("(λ x. "+from+")"), inputs)
		}
		output := atom("B.unit")
		switch n := sig.Results().Len(); n {
		case 0:
		case 1:
			output = fresh.codec(sig.Results().At(0).Type())
		default:
			for i := n - 1; i >= 0; i-- {
				output = app("B.pair", fresh.codec(sig.Results().At(i).Type()), output)
			}
		}
		fmt.Fprintf(&b, "inputs : B.Codec G.Args\ninputs = %s\n\noutput : B.Codec %s\noutput = %s\n\n", flat(inputs), result, flat(output))
		b.WriteString(`harness : B.Harness G.program
unfolding C.append C.copy C.extend C.fresh C.visit
harness = record {
  inputs = inputs;
  result = output;
  plan = λ w x. B.plan B.found;
  pre = λ w x. X.test (G.spec_pre w x) (B.plan B.found);
  post = λ w x r w'. X.test (G.spec_post w x r w') (B.plan B.found);
  written = λ i w x. ` + written + `;
}

pub observe : List ℕ → List ℕ
observe = B.observe harness
`)
	}
	modules["run_"+name] = header(b.String()) + "from goverify.GV.Runner use ways\nfrom std.Option use none\nuse goverify.Generated." + name + " as G\n" + uses + "\n" + b.String()
}

// Request prints the module whose reply is the answer to one request.
func Request(name string, words []uint64) string {
	list := "[]"
	if len(words) > 0 {
		list = "[ " + strings.Trim(strings.ReplaceAll(fmt.Sprint(words), " ", ", "), "[]") + " ]"
	}
	return "from Prim.Native.Nat use ℕ\nfrom std.List use List, [], ◌∷◌\nfrom goverify.Generated.run_" + name + " use observe\n\n" +
		"reply : List ℕ\nreply = observe " + list + "\n"
}

// codec reads and writes a value of type t.
func (d *definitions) codec(t types.Type) term {
	guard.Depth()
	if _, _, ok := integerWidth(t); ok {
		return atom("B.integer")
	}
	if _, ok := floatWidth(t); ok {
		return atom("B.integer")
	}
	if _, ok := complexWidth(t); ok {
		return app("B.pair", atom("B.integer"), atom("B.integer"))
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		if isBool(t) {
			return atom("B.bool")
		}
		if isString(t) {
			return app("B.list", atom("B.integer"))
		}
	case *types.Pointer:
		return app("B.reference", d.slots(x.Elem()), d.codec(x.Elem()))
	case *types.Slice:
		return app("B.slice", d.encoding(x.Elem()), d.codec(x.Elem()))
	case *types.Map:
		return app("B.map", d.encoding(x.Key()), d.encoding(x.Elem()), d.codec(x.Key()), d.codec(x.Elem()))
	case *types.Array:
		return app("B.array", length(x), d.codec(x.Elem()))
	case *types.Struct:
		out := atom("B.unit")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("B.pair", d.codec(x.Field(i).Type()), out)
		}
		return out
	}
	unsupported("the exchange of type %s with Go", t)
	return term{}
}

// slots lays out an object of type t. The fields of a struct have one each.
func (d *definitions) slots(t types.Type) term {
	x, ok := guard.Underlying(t).(*types.Struct)
	if !ok {
		return app("B.one_slot", d.encoding(t))
	}
	out := atom("B.no_slots")
	for i := x.NumFields() - 1; i >= 0; i-- {
		out = app("B.slots", d.encoding(x.Field(i).Type()), out)
	}
	return out
}

// Growth says for a kind of elements how many slots one append can lack.
// Zero stands for any number.
type Growth struct{ Layout, Most uint64 }

// Layouts lists the kinds of elements that a program and its callees append.
func Layouts(p *ir.Program, links Links) []Growth {
	guard.Depth()
	var out []Growth
	note := func(g Growth) {
		i := slices.IndexFunc(out, func(x Growth) bool { return x.Layout == g.Layout })
		switch {
		case i < 0:
			out = append(out, g)
		case out[i].Most != 0 && (g.Most == 0 || g.Most > out[i].Most):
			out[i] = g
		}
	}
	var walk func(c ir.Cmd)
	walk = func(c ir.Cmd) {
		guard.Depth()
		switch x := c.(type) {
		case ir.Append:
			note(Growth{uint64(x.Layout), uint64(len(x.Elements))})
		case ir.Bytes:
			note(Growth{uint64(x.Layout), 0})
		}
		_, inner := ir.Parts(c)
		for _, c := range inner {
			walk(c)
		}
	}
	walk(guard.Ptr(p).Body)
	for i := range links {
		for _, g := range Layouts(links[i].Program, links[i].Helpers) {
			note(g)
		}
	}
	return out
}
