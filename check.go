package main

import (
	"go/token"
	"os"
	"slices"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/guard"
)

type checker struct {
	src        *source
	automatic  bool
	quiet      bool
	searchTime time.Duration // for each function
	quick      bool          // keep facts that a found proof doesn't need
	thorough   bool          // let the search try with more steps
	visiting   map[string]bool
	checked    map[string][]string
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
		command := "go-verify check"
		if s.safety && name == functionName(name) {
			command += " --safety"
		}
		dir := s.path
		if s.linked() {
			dir = s.workspace.caller
		} else {
			command += " " + strings.Join(functionFlags(name), " ")
		}
		for _, flag := range s.replayFlags() {
			command += " " + flag
		}
		if len(p.open) > 0 {
			detail += "\nOpen holes:\n"
			for _, h := range p.open {
				detail += "  ?" + h.Name + ": " + h.Why + "\n"
			}
		}
		detail += "\nTo continue manually, edit " + path + " and run\n" + command + " " + shellQuote(dir)
		if !s.safety && !s.linked() { // there is a contract to test
			test := "go-verify test " + strings.Join(append(functionFlags(name), s.replayFlags()...), " ")
			detail += "\nIf the contract may be wrong, look for a counterexample. This runs the Go code:\n" + test + " " + shellQuote(dir)
		}
	}
	fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), detail)
}

func (c *checker) check(name string) []string {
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
	p := c.prepare(name)
	c.verifyInput(p)
	a := p.a
	helpers := guard.Ptr(a.binding).spec.imports.helpers
	var open []string
	for _, name := range a.program.Sentinels {
		open = append(open, name+" (assumed stable non-nil error sentinel, comparable and distinct from other modeled errors)")
	}
	for i, dep := range a.deps {
		if a.self(i) {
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
			rest = c.check(t.name)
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
	checked[key] = open
	// The contract contains those of its function literals. Check them as
	// well if the function doesn't call them.
	delete(visiting, key)
	inner := key + " literals"
	visiting[inner] = true // a search is for the named function
	defer delete(visiting, inner)
	for _, lit := range c.selected().contracted(name) {
		if slices.ContainsFunc(a.deps, func(d dependency) bool { return d.name == lit }) {
			continue
		}
		var rest []string
		if d := diagnose(func() { rest = c.check(lit) }); d.status != 0 {
			delete(checked, key)
			fail(d.status, token.Position{}, "function literal %s: %s", lit, d.text)
		}
		if len(rest) > 0 {
			open = append(open, lit+" via "+strings.Join(rest, ", "))
		}
	}
	checked[key] = open
	return open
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
	if c.automatic && (len(c.visiting) == 1 || err != nil || untouched(string(proof))) {
		return c.searchAntt(a)
	}
	if err != nil {
		fail(unproved, token.Position{}, "%s: %v", path, err)
	}
	return &proofInput{a: a, path: path, proof: string(proof)}
}
