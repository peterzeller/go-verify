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
func (v *invocation) startModel(name string) *property.Process {
	s := v.selected()
	a := s.translate(name)
	links := s.linkHelpers(a, map[string]bool{})
	if v.runnerDir == "" {
		dir, err := os.MkdirTemp("", "go-verify-model-")
		must(err)
		v.runnerDir = dir
		compileRunner(dir)
	}
	return startRunner(a, links, v.runnerDir)
}

func (s *source) linkHelpers(a artifact, path map[string]bool) lean.Links {
	guard.Depth()
	b := guard.Ptr(a.binding)
	name := b.name
	if path[name] {
		fail(unsupported, s.pos(b.goFunction()), "recursive helper %s in concrete execution", name)
	}
	path[name] = true
	defer delete(path, name)
	var links lean.Links
	for _, d := range a.deps {
		if b.spec.imports.helpers[d.name] != nil {
			fail(unsupported, s.pos(b.goFunction()), "no concrete Lean implementation for %s", d.name)
		}
		helper := s.translate(d.name)
		links = append(links, lean.Linked{Program: helper.program, Helpers: s.linkHelpers(helper, path)})
	}
	return links
}

func startRunner(a artifact, links lean.Links, dir string) *property.Process {
	write(filepath.Join(dir, "Main.lean"), lean.Runnable(a.program, links))
	cmd := exec.Command("lean", "-Dlinter.unusedVariables=false", "--run", "Main.lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
	defer recordLeanTime("Model startup", time.Now())
	p, err := property.Start(cmd)
	must(err)
	var reply modelReply
	if err = p.Exchange(nil, &reply, time.Minute); err != nil || reply.Kind != "ready" {
		p.Close()
		fail(failure, token.Position{}, "starting Lean model: %v", err)
	}
	return p
}

// Probe the host allocator independently of the function under test. The
// runtime's single-element growth policy uses the old capacity (need - 1),
// element size and whether the object contains pointers. Bound the scratch
// allocation and avoid constructing large reflection types on a bad request.
func runtimeCapacity(layout, need uint64) (uint64, bool) {
	size := layout >> 1
	if size == 0 || need == 0 || size > 1<<16 || need > (8<<20)/size {
		return 0, false
	}
	n := int(need - 1)
	if n < 0 {
		return 0, false
	}
	return grownCapacity(size, layout&1 != 0, n)
}

// grownCapacity appends one element to a slice of n elements of the given
// size and returns the new capacity. It uses reflection to build the
// element type, so it is trusted through its unchecked specification.
func grownCapacity(size uint64, pointers bool, n int) (uint64, bool) {
	unit := reflect.TypeFor[byte]()
	if pointers {
		unit = reflect.TypeFor[*byte]()
	}
	unitSize := uint64(unit.Size())
	if unitSize == 0 || size%unitSize != 0 {
		return 0, false
	}
	elem := reflect.ArrayOf(int(size/unitSize), unit)
	full := reflect.MakeSlice(reflect.SliceOf(elem), n, n)
	return uint64(reflect.Append(full, reflect.Zero(elem)).Cap()), true
}

func (t *testRun) compare(o *observation) {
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
