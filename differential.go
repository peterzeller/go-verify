package main

import (
	"context"
	_ "embed"
	"errors"
	"fmt"
	"go/token"
	"os"
	"reflect"
	"slices"

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type modelReply struct {
	Kind      string
	Output    []uint64
	Issue     string
	Iteration int
}

// Project tests are sequential and share one directory for their models. It
// also reports whether the model leaves out an assert.
func (v *invocation) startModel(name string) (modelWorker, bool) {
	s := v.selected()
	a := s.translate(name)
	links := s.linkHelpers(a, map[string]bool{})
	if v.models == nil {
		dir, err := os.MkdirTemp("", "go-verify-model-")
		must(err)
		v.models = modelProject(dir)
	}
	return startRunner(a, links, v.models), skipsAsserts(a.program, links)
}

// skipsAsserts reports whether a program has an assert that can't be evaluated.
func skipsAsserts(p *ir.Program, links antt.Links) bool {
	guard.Depth()
	return slices.ContainsFunc(guard.Ptr(p).Asserts, func(x ir.Value) bool { return !ir.Executable(x) }) ||
		slices.ContainsFunc(links, func(l antt.Linked) bool { return skipsAsserts(l.Program, l.Helpers) })
}

func (s *source) linkHelpers(a artifact, path map[string]bool) antt.Links {
	guard.Depth()
	b := guard.Ptr(a.binding)
	name := a.key
	if path[name] {
		fail(unsupported, s.pos(b.goFunction()), "recursive helper %s in concrete execution", b.name)
	}
	path[name] = true
	defer delete(path, name)
	links := make(antt.Links, 0, len(a.deps))
	for _, d := range a.deps {
		if b.spec.imports.helpers[d.name] != nil {
			fail(unsupported, s.pos(b.goFunction()), "no concrete implementation for %s", d.name)
		}
		if d.abstract {
			fail(unsupported, s.pos(b.goFunction()), "the model can't run the interface method %s", d.name)
		}
		t := s.target(d.name)
		helper := t.src.translate(t.name)
		links = append(links, antt.Linked{Program: helper.program, Helpers: t.src.linkHelpers(helper, path)})
	}
	return links
}

func startRunner(a artifact, links antt.Links, p *anttProject) modelWorker {
	m, err := newAnttModel(p, a.program, links)
	if err != nil {
		fail(failure, token.Position{}, "%v", err)
	}
	return m
}

// Probe the host allocator independently of the function under test. The
// runtime's growth policy uses the old capacity, the new length, the element
// size and whether the object contains pointers. Bound the scratch
// allocation and avoid constructing large reflection types on a bad request.
func runtimeCapacity(layout, old, need uint64) (uint64, bool) {
	if layout == ir.ExactLayout {
		return need, need <= 8<<20
	}
	size := layout >> 1
	if size == 0 || old >= need || size > 1<<16 || need > (8<<20)/size {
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
	full := reflect.MakeSlice(reflect.SliceOf(elem), int(old), int(old))
	more := reflect.MakeSlice(reflect.SliceOf(elem), int(need-old), int(need-old))
	return uint64(reflect.AppendSlice(full, more).Cap()), true
}

func (t *testRun) compare(o *observation) {
	// The model checks no permissions, so it accepts inputs that the native
	// worker discards for overlapping ones.
	if o.Kind == "discarded" && o.Denied {
		return
	}
	// Never rerun the target Go function or use its result to fill in the
	// model's output.
	var m modelReply
	err := t.modelWorker.Exchange(slices.Concat([]uint64{0}, o.Input), &m, t.timeout)
	if errors.Is(err, context.DeadlineExceeded) {
		fail(inconclusive, token.Position{}, "the model timed out")
	}
	must(err)
	if m.Kind == "growth" {
		o.incomplete = "the result depends on the order of a map or on slice growth beyond the probe budget"
		return
	}
	compareObservation(o, m)
	if t.partial && o.incomplete == "" {
		o.incomplete = "non-executable assert"
	}
}

func compareObservation(o *observation, m modelReply) {
	switch m.Kind {
	case "unreachable":
		o.modelKind = "unreachable"
		o.model = "COUNTEREXAMPLE reached a panic or a call marked unreachable (model trace)"
		return
	case "assertion":
		if len(m.Output) != 1 {
			fail(failure, token.Position{}, "invalid assertion report from the model")
		}
		o.modelKind, o.assertion = "assertion", m.Output[0]
		o.model = "COUNTEREXAMPLE reached a false assert (model trace)"
		return
	case "unsupported":
		o.incomplete = "the model reached an unsupported operation"
		return
	case "fuel":
		o.incomplete = "the model reached the step limit"
		return
	case "decode", "":
		fail(failure, token.Position{}, "the model could not decode the concrete input")
	case "partial":
		o.incomplete = "the postcondition includes a non-executable predicate"
	}
	if m.Issue == "unsupported" {
		o.incomplete = "non-executable invariant"
	} else if m.Issue != "" {
		o.loopIssue = true
		o.modelKind = m.Issue
		o.model = fmt.Sprintf("COUNTEREXAMPLE %s at loop head after %d completed iterations (model trace)", m.Issue, m.Iteration)
	}
	mismatch := ""
	// The model uses full shares. The native worker also
	// compares unborrowed cells with the entry snapshot.
	if m.Kind != o.Kind && m.Kind != "partial" && o.Kind != "mutation" {
		mismatch = fmt.Sprintf("Go %s, model %s", o.Kind, m.Kind)
	}
	if !slices.Equal(o.Output, m.Output) {
		mismatch += fmt.Sprintf(" observable state differs (unsigned words) Go %v, model %v", o.Output, m.Output)
	}
	if mismatch != "" {
		if o.model != "" {
			o.model += "\n"
		}
		o.modelKind += "mismatch-" + m.Kind
		o.model += "SEMANTIC MISMATCH " + mismatch
	}
}
