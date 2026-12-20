package main

import (
	"context"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
	"github.com/peterzeller/go-verify/internal/property/worker"
)

type testOptions struct {
	count    int
	seed     int64
	replay   string
	strength bool
	timeout  time.Duration
}

type testRun struct {
	testOptions
	name     string
	src      *source
	adapter  *property.Adapter
	goWorker *property.Process
}
type observation struct {
	worker.GVReply
}

func (s *source) adapter(b *binding) *property.Adapter {
	if len(b.opaqueInputs()) != 0 {
		fail(unsupported, b.d.name.pos, "native property testing cannot construct opaque inputs")
	}
	a := &property.Adapter{Contract: s.signature(b), Package: s.pkg}
	add := func(pre bool, clauses []*expr, text []string) {
		l := newLogic(s, b, !pre)
		for i, x := range clauses {
			v := l.formula(x)
			a.Clauses = append(a.Clauses, property.Clause{Position: guard.Ptr(x).pos, Text: strings.Join(strings.Fields(guard.At(text, i)), " "), Pre: pre, Value: v})
		}
	}
	add(true, b.d.requires, b.d.input)
	b.d.eachRegion(a.Contract, func(path borrowPath, check ir.Value) {
		a.Clauses = append(a.Clauses, property.Clause{Position: guard.Ptr(path.view).pos, Text: "borrows " + path.mode() + "(" + path.String() + ")", Pre: true, Value: check})
	})
	a.Contract.Pre = boolLiteral(true)
	for _, c := range a.Clauses {
		a.Contract.Pre = conjoin(a.Contract.Pre, c.Value)
	}
	add(false, b.d.ensures, b.d.output)
	return a
}

func (v *invocation) testProperties(name string) int {
	s, opts := v.selected(), v.test
	if opts.count < 1 || opts.timeout <= 0 {
		fail(invalid, token.Position{}, "--cases and --timeout must be positive")
	}
	b := s.bind(name)
	a := s.adapter(b)
	if fn := b.goFunction(); fn.Body == nil {
		fail(unsupported, s.pos(fn), "missing Go body")
	}
	run := &testRun{testOptions: opts, name: name, src: s, adapter: a}
	dir, err := os.MkdirTemp("", "go-verify-test-")
	must(err)
	defer os.RemoveAll(dir)
	var files []string
	for _, f := range s.files {
		files = append(files, "./"+filepath.Base(s.pos(f).Filename))
	}
	cmd, err := a.Build(dir, s.path, s.pkg.Name(), name, files)
	must(err)
	for _, i := range a.Skipped {
		c := guard.At(a.Clauses, i)
		fmt.Printf("UNTESTED %s higher-order clause %s\n", c.Position, c.Text)
		if c.Pre {
			fmt.Println("INCONCLUSIVE cannot establish the input domain")
			return inconclusive
		}
	}
	if len(b.d.assumes) > 0 || len(b.spec.imports.helpers) > 0 {
		fmt.Println("Testing actual helper bodies. Proof assumptions remain unchanged.")
	}
	if len(b.d.loops) > 0 {
		fmt.Println("Testing does not check loop annotations.")
	}
	if len(b.d.unreachable) > 0 {
		fmt.Println("Testing does not check unreachable call sites.")
	}
	run.goWorker, err = property.Start(cmd)
	if err != nil {
		fail(failure, token.Position{}, "cannot start the native Go worker: %v", err)
	}
	defer run.goWorker.Close()
	return run.search()
}

func (t *testRun) try(c property.Case) observation {
	var o observation
	request := struct {
		Case         property.Case
		Alternatives bool
	}{c, t.strength && len(t.adapter.Skipped) == 0}
	err := t.goWorker.Exchange(request, &o.GVReply, t.timeout)
	if errors.Is(err, context.DeadlineExceeded) {
		fail(inconclusive, token.Position{}, "Go time limit %s for %s. Divergence is unknown.", t.timeout, c)
	}
	must(err)
	t.validate(o.GVReply)
	return o
}

// The native worker runs in another process with the tested package.
// Check protocol tags and indices before using a reply in a report or count.
func (t *testRun) validate(r worker.GVReply) {
	switch r.Kind {
	case "worker":
		fail(failure, token.Position{}, "worker error: %s", r.Detail)
	case "failed", "unsafe-pre", "unsafe-post", "discarded":
		clauses := t.adapter.Clauses
		if r.Clause < 0 || r.Clause >= len(clauses) || clauses[r.Clause].Pre != (r.Kind == "unsafe-pre" || r.Kind == "discarded") {
			fail(failure, token.Position{}, "invalid worker clause %d for %s", r.Clause, r.Kind)
		}
	case "invalid", "ok", "mutation", "panic":
		if r.Clause != -1 {
			fail(failure, token.Position{}, "unexpected clause for %s", r.Kind)
		}
	default:
		fail(failure, token.Position{}, "unknown worker response %q", r.Kind)
	}
}

func tally(bins []int, i int) {
	if i < 0 || i >= len(bins) {
		fail(failure, token.Position{}, "worker index %d out of range", i)
	}
	bins[i]++
}

func (o observation) failed() bool {
	return o.Kind != "ok" && o.Kind != "discarded" && o.Kind != "invalid"
}

func (t *testRun) search() int {
	a := t.adapter
	g := property.NewGenerator(a.Contract, t.seed)
	discarded := make([]int, len(a.Clauses))
	triggered := make([]int, len(a.Implications))
	tested, rejected := 0, 0
	advice := ""
	total := t.count
	if t.replay != "" {
		total = 1
	}
	fmt.Printf("Testing %s.%s (Go int = %d bits, seed %d)\n", t.src.pkg.Name(), t.name, ir.WordBits, t.seed)
	for i := 0; i < total; i++ {
		var c property.Case
		if t.replay != "" {
			var err error
			c, err = property.Replay(t.replay)
			if err != nil {
				fail(invalid, token.Position{}, "--case: %v", err)
			}
		} else {
			c = g.Next(i)
		}
		o := t.try(c)
		if o.Kind == "invalid" {
			fail(invalid, token.Position{}, "input %s: %s", c, o.Detail)
		}
		if o.failed() {
			if t.replay == "" {
				// A smaller candidate can diverge even when the original returned.
				// Preserve the known failure if that exhausts the worker.
				stopped := false
				c = property.Minimize(c, func(smaller property.Case) bool {
					if stopped {
						return false
					}
					var trial observation
					d := diagnose(func() { trial = t.try(smaller) })
					if d.status == inconclusive {
						stopped = true
						return false
					}
					if d.status != 0 {
						panic(d)
					}
					if trial.Kind != o.Kind || trial.Clause != o.Clause {
						return false
					}
					o = trial
					return true
				})
			}
			t.report(c, o)
			return unproved
		}
		if o.Kind == "discarded" {
			rejected++
			tally(discarded, o.Clause)
			continue
		}
		tested++
		if advice == "" && o.Alternative != "" {
			advice = fmt.Sprintf("ADVISORY input %s returned %s. The contract also permits %s.", c, o.Result, o.Alternative)
		}
		for _, j := range o.Triggered {
			tally(triggered, j)
		}
	}
	if advice != "" {
		fmt.Println(advice)
	}
	if t.strength && tested > 0 {
		for i, n := range triggered {
			if n == 0 {
				fmt.Printf("ADVISORY %s implication antecedent never held in %d admitted cases.\n", guard.At(a.Implications, i), tested)
			}
		}
	}
	for i, n := range discarded {
		if n > 0 {
			clause := guard.At(a.Clauses, i)
			fmt.Printf("Discarded %d at %s requires %s\n", n, clause.Position, clause.Text)
		}
	}
	status, code := "TESTED", verified
	if tested == 0 || len(a.Skipped) > 0 {
		status, code = "INCONCLUSIVE", inconclusive
	}
	if tested == 0 {
		fmt.Println("No inputs satisfied the preconditions.")
	}
	fmt.Printf("%s %d cases, %d discarded, %d untested clauses. Testing does not prove correctness or permissions.\n", status, tested, rejected, len(a.Skipped))
	return code
}

func (t *testRun) report(c property.Case, o observation) {
	if o.Kind != "ok" && o.Kind != "discarded" {
		fmt.Printf("COUNTEREXAMPLE %s\n", map[string]string{"failed": "postcondition failed", "unsafe-pre": "unsafe precondition", "unsafe-post": "unsafe postcondition", "mutation": "unexpected mutation", "panic": "Go panic"}[o.Kind])
		if o.Clause >= 0 {
			clause := guard.At(t.adapter.Clauses, o.Clause)
			keyword := "ensures"
			if clause.Pre {
				keyword = "requires"
			}
			fmt.Printf("%s %s %s\n", clause.Position, keyword, clause.Text)
		}
		if o.Detail != "" {
			fmt.Println(o.Detail)
		}
	}
	fmt.Println("Input:", c)
	if o.Result != "" {
		fmt.Println("Result:", o.Result)
	}
	if o.Changes != "" {
		fmt.Println("Final:", o.Changes)
	}
	args := []string{"go-verify", "test", "--func", t.name}
	if t.src.override != "" {
		args = append(args, "--spec-dir", shellQuote(t.src.override))
	}
	args = append(args, "--case", shellQuote(c.String()), shellQuote(t.src.path))
	fmt.Println("Replay:", strings.Join(args, " "))
}

func shellQuote(s string) string { return "'" + strings.ReplaceAll(s, "'", "'\\''") + "'" }
