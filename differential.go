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
	"slices"
	"time"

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
	write(filepath.Join(dir, "lean-toolchain"), toolchain)
	for _, m := range []struct{ name, src string }{{"GoVerify", library}, {"Execute", evaluator}, {"Runner", modelRunner}} {
		write(filepath.Join(dir, m.name+".lean"), m.src)
		compile(dir, m.name, failure)
	}
}

// Project tests are sequential. Each starts a fresh process for Main.lean
// after closing the previous worker, sharing only the compiled evaluator.
func (v *invocation) startModel(name string) *property.Process {
	a := v.src.translate(name)
	if v.runnerDir == "" {
		dir, err := os.MkdirTemp("", "go-verify-model-")
		must(err)
		v.runnerDir = dir
		compileRunner(dir)
	}
	return v.src.startRunner(a, v.runnerDir)
}

func (s *source) linkHelpers(a artifact, path map[string]bool) lean.Links {
	name := a.binding.name
	if path[name] {
		fail(unsupported, s.pos(a.binding.fn), "recursive helper %s in concrete execution", name)
	}
	path[name] = true
	defer delete(path, name)
	var links lean.Links
	for _, d := range a.deps {
		helper := s.translate(d.name)
		links = append(links, lean.Linked{Program: helper.program, Helpers: s.linkHelpers(helper, path)})
	}
	return links
}

func (s *source) startRunner(a artifact, dir string) *property.Process {
	write(filepath.Join(dir, "Main.lean"), lean.Runnable(a.program, s.linkHelpers(a, map[string]bool{})))
	cmd := exec.Command("lean", "-Dlinter.unusedVariables=false", "--run", "Main.lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
	p, err := property.Start(cmd)
	must(err)
	var reply modelReply
	if err = p.Exchange(nil, &reply, time.Minute); err != nil || reply.Kind != "ready" {
		p.Close()
		fail(failure, token.Position{}, "starting Lean model: %v", err)
	}
	return p
}

func (t *testRun) compare(o *observation) {
	var m modelReply
	err := t.leanWorker.Exchange(o.Input, &m, t.timeout)
	if errors.Is(err, context.DeadlineExceeded) {
		fail(inconclusive, token.Position{}, "Lean execution timed out")
	}
	must(err)
	compareObservation(o, m)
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
	if m.Kind != o.Kind && m.Kind != "partial" {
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
