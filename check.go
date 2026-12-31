package main

import (
	"fmt"
	"go/token"
	"os"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/guard"
)

type checker struct {
	src        *source
	automatic  bool
	quiet      bool
	project    bool          // check several functions, without the goals of untouched proofs
	searchTime time.Duration // for each function
	quick      bool          // keep facts that a found proof doesn't need
	thorough   bool          // let the search try with more steps
	named      string        // the key of the function to check
	visiting   map[string]bool
	checked    map[string]*proved
	failed     map[string]diagnostic   // searches without a result
	clean      bool                    // the --no-cache option
	projects   map[string]*anttProject // by module root
	tmp        string                  // for projects without a cache
}

// A checker can be reused across package selections. Validate its state
// once at the entry to an operation and keep that selection for its duration.
func (c *checker) selected() *source {
	return guard.Ptr(c.src)
}

// TestMain can collect elapsed times without wrapping the executable or
// changing how failures, timeouts and worker shutdown are handled.
var recordTime = func(stage string, start time.Time) {}

type proofInput struct {
	a           artifact
	path, proof string
	open        []antt.Hole // what the search left
}

// checkCommand returns the command that checks one function, and the directory
// to pass to it.
func (c *checker) checkCommand(name string) (command, dir string) {
	s := c.selected()
	command, dir = "go-verify check", s.path
	if s.safety && name == functionName(name) {
		command += " --safety"
	}
	if s.linked() {
		dir = s.workspace.caller
	} else {
		command += " " + strings.Join(functionFlags(name), " ")
	}
	for _, flag := range s.replayFlags() {
		command += " " + flag
	}
	return command, dir
}

func (c *checker) verifyInput(p *proofInput) {
	a := p.a
	name := guard.Ptr(a.binding).name
	d := diagnose(func() { c.verifyAntt(p) })
	if d.status == 0 {
		return
	}
	detail := strings.ReplaceAll(d.text, "src/Proof/"+anttKey(a.key)+".antt", p.path)
	if c.automatic && d.status == unproved {
		s := c.selected()
		_, path := s.paths(name)
		command, dir := c.checkCommand(name)
		if len(p.open) > 0 {
			detail += "\nOpen holes:\n"
			for _, h := range p.open {
				detail += "  ?" + h.Name + ": " + h.Why + "\n"
			}
		}
		detail += "\nTo continue manually, edit " + path + " and run\n" + command + " " + shellQuote(dir)
		if fn := a.binding.fn; !s.safety && !s.linked() && (fn == nil || fn.lit == nil && len(a.binding.captured()) == 0 && !s.starts(fn) && s.inits[fn.decl] == "") { // there is a contract that it can test
			test := "go-verify test " + strings.Join(append(functionFlags(name), s.replayFlags()...), " ")
			detail += "\nIf the contract may be wrong, look for a counterexample. This runs the Go code:\n" + test + " " + shellQuote(dir)
		}
	}
	fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), detail)
}

// check proves a function and what belongs to it: the functions that it calls
// and the contracts of the function literals in all of these. A literal that
// nothing calls is not on the chain of calls that leads to it.
func (c *checker) check(name string) []string {
	src := c.selected()
	defer func() { c.src = src }()
	root := target{src, name}
	c.named = src.keyFor(name)
	seen, queue := map[target]bool{root: true}, []target{root}
	var open []string
	for len(queue) > 0 {
		t := queue[0]
		queue = queue[1:]
		c.src = t.src
		var p *proved
		if d := diagnose(func() { p = c.prove(t.name) }); d.status != 0 {
			if t != root {
				d.text = fmt.Sprintf("%s %s: %s", c.selected().kindOf(t.name), t.name, d.text)
			}
			fail(d.status, token.Position{}, "%s", d.text)
		}
		for _, assumption := range p.open {
			if t != root {
				assumption = t.name + " via " + assumption
			}
			open = append(open, assumption)
		}
		for _, next := range p.related {
			if !seen[next] {
				seen[next] = true
				queue = append(queue, next)
			}
		}
	}
	return open
}

// A proved function has an accepted proof, and so does each one that it calls
// unless the contract assumes it.
type proved struct {
	open    []string // assumptions
	related []target // see source.related
}

// prove follows the calls of a function. The functions on the way are in
// c.visiting, so a cycle of calls is found from every function in it.
func (c *checker) prove(name string) *proved {
	guard.Depth()
	visiting, checked := c.visiting, c.checked
	if visiting == nil || checked == nil {
		guard.Reject("no proof session selected")
	}
	key := c.selected().keyFor(name)
	if visiting[key] {
		fail(unsupported, token.Position{}, "mutual recursion through %s; a function can only call itself directly", name)
	}
	if out, ok := checked[key]; ok {
		return out
	}
	visiting[key] = true
	defer delete(visiting, key)
	if d, ok := c.failed[key]; ok {
		panic(d)
	}
	var p *proofInput
	if d := diagnose(func() { p = c.prepare(name); c.verifyInput(p) }); d.status != 0 {
		if c.automatic && d.status == unproved { // another caller would search again
			if c.failed == nil {
				c.failed = map[string]diagnostic{}
			}
			c.failed[key] = d
		}
		panic(d)
	}
	a := p.a
	helpers := guard.Ptr(a.binding).spec.imports.helpers
	var open []string
	for _, name := range a.program.Sentinels {
		open = append(open, name+" (assumed stable non-nil error sentinel, comparable and distinct from other modeled errors)")
	}
	for i, dep := range a.deps {
		if a.self(i) || dep.abstract {
			continue
		}
		if helpers[dep.name] != nil {
			open = append(open, guard.Ptr(a.binding).spec.imports.describe(dep.name))
			continue
		}
		var rest []string
		d := diagnose(func() {
			t := c.src.target(dep.name)
			prev := c.src
			defer func() { c.src = prev }()
			c.src = t.src
			rest = c.prove(t.name).open
		})
		if d.status != 0 {
			if !dep.assumed || d.status == failure {
				fail(d.status, token.Position{}, "dependency %s: %s", dep.name, d.text)
			}
			open = append(open, dep.name+" (assumed, no accepted proof)")
		} else if len(rest) > 0 {
			if !dep.assumed {
				fail(unproved, token.Position{}, "dependency %s is conditional: %s", dep.name, strings.Join(rest, ", "))
			}
			open = append(open, dep.name+" via "+strings.Join(rest, ", "))
		}
	}
	out := &proved{open, c.selected().related(a)}
	checked[key] = out
	return out
}

// prepare reads the saved proof or searches for one. The check prints the
// program again, so no generated file can be stale.
func (c *checker) prepare(name string) *proofInput {
	s := c.selected()
	a := s.translate(name)
	_, path := s.paths(name)
	proof, err := os.ReadFile(path)
	// The prove command searches for the function that it names, and for one
	// that this calls unless somebody has worked on a proof.
	if c.automatic && (s.keyFor(name) == c.named || err != nil || untouched(string(proof))) {
		return c.searchAntt(a)
	}
	if err != nil {
		fail(unproved, token.Position{}, "%s: %v", path, err)
	}
	return &proofInput{a: a, path: path, proof: string(proof)}
}
