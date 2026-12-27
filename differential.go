package main

import (
	"context"
	_ "embed"
	"errors"
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"time"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/lean"
	"github.com/peterzeller/go-verify/internal/property"
)

//go:embed lean/Execute.lean
var evaluator string

//go:embed lean/Runner.lean
var modelRunner string

type modelReply struct {
	Kind      string
	Output    []uint64
	Issue     string
	Iteration int
}

func compileRunner(dir string) {
	installLibrary(dir)
	for _, m := range []struct{ name, src string }{{"Execute", evaluator}, {"Runner", modelRunner}} {
		write(filepath.Join(dir, m.name+".lean"), m.src)
		compile(dir, m.name, failure)
	}
}

// Project tests are sequential. Each starts a fresh process for Main.lean
// after closing the previous worker, sharing only the compiled evaluator.
// It also reports whether the model leaves out an assert.
func (v *invocation) startModel(name string) (*property.Process, bool) {
	s := v.selected()
	a := s.translate(name)
	links := s.linkHelpers(a, map[string]bool{})
	if v.runnerDir == "" {
		dir, err := os.MkdirTemp("", "go-verify-model-")
		must(err)
		v.runnerDir = dir
		compileRunner(dir)
	}
	return startRunner(a, links, v.runnerDir), skipsAsserts(a.program, links)
}

// skipsAsserts reports whether a program has an assert that can't be evaluated.
func skipsAsserts(p *ir.Program, links lean.Links) bool {
	guard.Depth()
	return slices.ContainsFunc(guard.Ptr(p).Asserts, func(x ir.Value) bool { return !ir.Executable(x) }) ||
		slices.ContainsFunc(links, func(l lean.Linked) bool { return skipsAsserts(l.Program, l.Helpers) })
}

func (s *source) linkHelpers(a artifact, path map[string]bool) lean.Links {
	guard.Depth()
	b := guard.Ptr(a.binding)
	name := a.key
	if path[name] {
		fail(unsupported, s.pos(b.goFunction()), "recursive helper %s in concrete execution", name)
	}
	path[name] = true
	defer delete(path, name)
	links := make(lean.Links, 0, len(a.deps))
	for _, d := range a.deps {
		if b.spec.imports.helpers[d.name] != nil {
			fail(unsupported, s.pos(b.goFunction()), "no concrete Lean implementation for %s", d.name)
		}
		t := s.target(d.name)
		helper := t.src.translate(t.name)
		links = append(links, lean.Linked{Program: helper.program, Helpers: t.src.linkHelpers(helper, path)})
	}
	return links
}

func startRunner(a artifact, links lean.Links, dir string) *property.Process {
	p, err := startModule(dir, "Main", lean.Runnable(a.program, links), time.Minute)
	if err != nil {
		fail(failure, token.Position{}, "starting Lean model: %v", err)
	}
	return p
}

// Run a module's main as a model process and wait until it is ready.
func startModule(dir, name, src string, timeout time.Duration) (*property.Process, error) {
	write(filepath.Join(dir, name+".lean"), src)
	cmd := exec.Command("lean", "-Dlinter.unusedVariables=false", "--run", name+".lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
	defer recordLeanTime("Model startup", time.Now())
	p, err := property.Start(cmd)
	if err != nil {
		return nil, err
	}
	var reply modelReply
	if err = p.Exchange(nil, &reply, timeout); err != nil || reply.Kind != "ready" {
		p.Close()
		return nil, fmt.Errorf("model not ready: %v %q", err, reply.Kind)
	}
	return p, nil
}

// A modelPool runs many programs in one Lean process, which elaborates the
// shared imports once. Requests for one case are sent after selecting it.
// A failed exchange closes the process, so the next request starts it again.
// If the combined module does not start, each case starts its own process.
type modelPool struct {
	dir     string
	cases   []lean.RunCase
	process *property.Process
	current int
	single  bool
}

func newModelPool(dir string, cases []lean.RunCase) *modelPool {
	return &modelPool{dir: dir, cases: cases}
}

func (m *modelPool) Close() {
	m.process.Close()
	m.process = nil
}

// The worker for case i. Start the shared process here rather than in the
// first request, which has a short deadline.
func (m *modelPool) worker(i int) modelWorker {
	c := &poolCase{pool: m, index: i}
	if err := m.start(); err != nil {
		return c
	}
	if m.single {
		p, err := startModule(m.dir, "Main", lean.Runnable(m.cases[i].Program, m.cases[i].Links), time.Minute)
		if err != nil {
			fail(failure, token.Position{}, "starting Lean model: %v", err)
		}
		c.own = p
	}
	return c
}

func (m *modelPool) start() error {
	if m.process != nil || m.single {
		return nil
	}
	p, err := startModule(m.dir, "Cases", lean.RunnableSet(m.cases), 10*time.Minute)
	if err != nil {
		// One program that does not elaborate must not stop the others.
		m.single = true
		return nil
	}
	m.process, m.current = p, 0
	return nil
}

type poolCase struct {
	pool  *modelPool
	index int
	own   *property.Process
}

func (c *poolCase) Exchange(req, response any, timeout time.Duration) error {
	if c.own != nil {
		return c.own.Exchange(req, response, timeout)
	}
	m := c.pool
	if err := m.start(); err != nil {
		return err
	}
	if m.process == nil {
		return fmt.Errorf("Lean model case %d did not start", c.index)
	}
	if m.current != c.index {
		var reply modelReply
		if err := m.process.Exchange(c.index, &reply, timeout); err != nil || reply.Kind != "ready" {
			m.Close()
			return fmt.Errorf("selecting Lean model case %d: %v %q", c.index, err, reply.Kind)
		}
		m.current = c.index
	}
	err := m.process.Exchange(req, response, timeout)
	if err != nil {
		m.Close()
	}
	return err
}

// The pool owns the shared process.
func (c *poolCase) Close() { c.own.Close() }

// Probe the host allocator independently of the function under test. The
// runtime's single-element growth policy uses the old capacity (need - 1),
// element size and whether the object contains pointers. Bound the scratch
// allocation and avoid constructing large reflection types on a bad request.
func runtimeCapacity(layout, need uint64) (uint64, bool) {
	size := layout >> 1
	if size == 0 || need == 0 || size > 1<<16 || need > (8<<20)/size {
		return 0, false
	}
	unit := reflect.TypeFor[byte]()
	if layout&1 != 0 {
		unit = reflect.TypeFor[*byte]()
	}
	unitSize := uint64(unit.Size())
	if unitSize == 0 || size%unitSize != 0 {
		return 0, false
	}
	elem := reflect.ArrayOf(int(size/unitSize), unit)
	n := int(need - 1)
	full := reflect.MakeSlice(reflect.SliceOf(elem), n, n)
	return uint64(reflect.Append(full, reflect.Zero(elem)).Cap()), true
}

func (t *testRun) compare(o *observation) {
	// The model checks no permissions, so it accepts inputs that the native
	// worker discards for overlapping ones.
	if o.Kind == "discarded" && o.Denied {
		return
	}
	// Replay the pure Lean run with the requested choices. Never rerun the
	// target Go function or use its result to fill in the model's output.
	var choices []uint64
	deadline := time.Now().Add(t.timeout)
	// Every replay starts from scratch. Bound the total work even if a
	// malformed worker keeps requesting the same allocation.
	const maxReplays = 4096
	for replay := range maxReplays {
		var m modelReply
		start := time.Now()
		request := slices.Concat([]uint64{uint64(replay)}, choices, o.Input)
		err := t.leanWorker.Exchange(request, &m, time.Until(deadline))
		recordLeanTime("Model requests", start)
		if errors.Is(err, context.DeadlineExceeded) {
			fail(inconclusive, token.Position{}, "Lean execution timed out")
		}
		must(err)
		if m.Kind != "growth" {
			compareObservation(o, m)
			if t.partial && o.incomplete == "" {
				o.incomplete = "non-executable assert"
			}
			return
		}
		if len(m.Output) != 2 {
			fail(failure, token.Position{}, "invalid growth request from Lean")
		}
		layout, need := m.Output[0], m.Output[1]
		capacity, ok := runtimeCapacity(layout, need)
		if !ok {
			o.incomplete = "slice growth exceeds the differential probe budget"
			return
		}
		choices = append(choices, layout, need, capacity)
	}
	o.incomplete = "slice growth exceeds the differential replay budget"
}

func compareObservation(o *observation, m modelReply) {
	switch m.Kind {
	case "unreachable":
		o.modelKind = "unreachable"
		o.model = "COUNTEREXAMPLE reached a call marked unreachable (Lean trace)"
		return
	case "assertion":
		if len(m.Output) != 1 {
			fail(failure, token.Position{}, "invalid assertion report from Lean")
		}
		o.modelKind, o.assertion = "assertion", m.Output[0]
		o.model = "COUNTEREXAMPLE reached a false assert (Lean trace)"
		return
	case "unsupported":
		o.incomplete = "Lean execution reached an unsupported operation"
		return
	case "fuel":
		o.incomplete = "Lean execution reached the step limit"
		return
	case "decode", "":
		fail(failure, token.Position{}, "Lean could not decode the concrete input")
	case "partial":
		o.incomplete = "Lean postcondition includes a non-executable predicate"
	}
	if m.Issue == "unsupported" {
		o.incomplete = "non-executable invariant"
	} else if m.Issue != "" {
		o.loopIssue = true
		o.modelKind = m.Issue
		o.model = fmt.Sprintf("COUNTEREXAMPLE %s at loop head after %d completed iterations (Lean trace)", m.Issue, m.Iteration)
	}
	mismatch := ""
	// Concrete Lean execution uses full shares. The native worker also
	// compares unborrowed cells with the entry snapshot.
	if m.Kind != o.Kind && m.Kind != "partial" && o.Kind != "mutation" {
		mismatch = fmt.Sprintf("Go %s, Lean %s", o.Kind, m.Kind)
	}
	if !slices.Equal(o.Output, m.Output) {
		mismatch += fmt.Sprintf(" observable state differs (unsigned words) Go %v, Lean %v", o.Output, m.Output)
	}
	if mismatch != "" {
		if o.model != "" {
			o.model += "\n"
		}
		o.modelKind += "mismatch-" + m.Kind
		o.model += "SEMANTIC MISMATCH " + mismatch
	}
}
