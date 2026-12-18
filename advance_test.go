package main

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
	"golang.org/x/tools/go/packages"
)

func TestCallsInExpressions(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "calls.go"), `package calls
type Box struct{ Value int }
func (b Box) Get() int { return b.Value }
func Sum(x, y int) int { return x + y }
func Add(b Box) int { return Sum(b.Get(), b.Get()+1) + 2 }
func Guard(b Box) bool { return b.Value != 0 && b.Get() != 0 }
func (b *Box) Next() int { b.Value++; return b.Value }
func Nested(b *Box) int { return 1 + b.Next() }
func stop(v ...any) {}
func Halt(x int) int { if x == 0 { stop(x) }; return x }
func Active(b Box) int { return b.Get() }
`)
	spec := filepath.Join(dir, "calls.goverify")
	write(spec, `package calls
func (b Box) Get() int { ensures result == b.Value }
func Sum(x, y int) int { ensures result == x + y }
func Add(b Box) int { ensures result == b.Value + b.Value + 3 }
func Guard(b Box) bool {}
func (b *Box) Next() int { borrows write(b) }
func Nested(b *Box) int { borrows write(b) }
func Halt(x int) int { unreachable stop }
func Active(b Box) int { unreachable Box.Get }
`)
	s := load(dir, "")
	a := s.translate("Add")
	first := a.program.Body.(ir.Call)
	second := first.Next.(ir.Call)
	sum := second.Next.(ir.Call)
	fields := sum.Args.Node.(ir.Record).Fields
	if a.deps[first.ID].name != "Box.Get" || second.ID != first.ID || first.Result == second.Result ||
		a.deps[sum.ID].name != "Sum" || fields[0].Node != first.Result || fields[1].Node.(ir.Binary).X.Node != second.Result ||
		sum.Next.(ir.Return).Result.Node.(ir.Binary).X.Node != sum.Result {
		t.Fatal("nested calls must bind one result per occurrence in evaluation order")
	}
	expect(t, unsupported, "conditionally evaluated", func() { s.translate("Guard") })
	expect(t, unsupported, "write helper", func() { s.translate("Nested") })
	expect(t, unsupported, "standalone call", func() { s.translate("Active") })
	halt := s.translate("Halt")
	if _, ok := halt.program.Body.(ir.If).Then.(ir.Reject); !ok || len(halt.deps) != 0 {
		t.Fatal("a marked site must stop before argument evaluation, without assuming the helper")
	}
	for _, tc := range []struct {
		clause, reason string
		status         int
	}{
		{"unreachable stop unreachable stop", "duplicate unreachable", invalid},
		{"unreachable other", "variadic", unsupported},
		{"unreachable stop unreachable other", "unused unreachable", invalid},
		{"assumes stop unreachable stop", "unused assumption", invalid},
		{"", "variadic", unsupported},
	} {
		override := t.TempDir()
		write(filepath.Join(override, "calls.goverify"), strings.Replace(contents(t, spec), "unreachable stop", tc.clause, 1))
		expect(t, tc.status, tc.reason, func() { load(dir, override).translate("Halt") })
	}
}

func TestParserAdvanceProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	t.Parallel()
	s := load(".", "")
	c := checker{src: s}
	defer func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	}()
	for _, tc := range []struct {
		name string
		deps []dependency
	}{
		{"appendToken", nil},
		{"parser.pop", []dependency{{"parser.cur", false}}},
		{"parser.eat", []dependency{{"parser.cur", false}, {"parser.pop", false}}},
	} {
		a := s.translate(tc.name)
		if !reflect.DeepEqual(a.deps, tc.deps) {
			t.Fatalf("%s dependencies: %v", tc.name, a.deps)
		}
		_, proof := s.paths(tc.name)
		c.prove(a, proof, []byte(contents(t, proof)))
	}
	t.Run("token stream", func(t *testing.T) {
		// Type-check the loop against the real parser and the appendToken
		// helper proved above, without adding a test function to the CLI.
		const dir = "testdata/tokenstream/"
		file := filepath.Join(s.path, "assemble.go")
		pkgs, err := packages.Load(&packages.Config{
			Dir:     s.path,
			Mode:    packages.LoadSyntax,
			Overlay: map[string][]byte{file: []byte(contents(t, dir+"assemble.go"))},
		}, ".")
		if err != nil || len(pkgs) != 1 {
			t.Fatalf("loading parser with test loop: %v (%d packages)", err, len(pkgs))
		}
		src := packageSource(pkgs[0], "")
		src.contracts[filepath.Join(s.path, "assemble.goverify")] = parseSpec(dir + "assemble.goverify")
		a := src.translate("assemble")
		if !reflect.DeepEqual(a.deps, []dependency{{"appendToken", false}}) {
			t.Fatalf("unexpected token stream dependencies: %v", a.deps)
		}
		const proof = dir + "proofs/assemble.lean"
		expect(t, verified, "", func() { c.prove(a, proof, []byte(contents(t, proof))) })
	})
	for _, tc := range []struct{ name, method, from, to string }{
		{"pop at EOF", "parser.pop", `requires p.toks[p.at].text != ""`, ""},
		{"missing sentinel", "parser.pop", `p.toks[len(p.toks) - 1].text == ""`, "true"},
		{"eat EOF", "parser.eat", `requires s != ""`, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s.override = t.TempDir()
			spec := contents(t, "parser.goverify")
			if !strings.Contains(spec, tc.from) {
				t.Fatal("missing clause", tc.from)
			}
			write(filepath.Join(s.override, "parser.goverify"), strings.Replace(spec, tc.from, tc.to, 1))
			expect(t, unproved, "unsolved goals", func() { c.prove(s.translate(tc.method), tc.method, []byte(skeleton)) })
		})
	}
}

func testAdvanceWorkers(t *testing.T, runner string) {
	t.Helper()
	for _, name := range []string{"parser.pop", "parser.eat"} {
		t.Run(name, func(t *testing.T) {
			tr := testWorkers(t, runner, ".", name, true)
			type replay struct{ input, kind, result string }
			cases := []replay{
				{`{"p":{"at":0,"toks":[{"text":"sample"},{}]}}`, "ok", "sample"},
				{`{"p":{"at":0,"toks":[{}]}}`, "discarded", ""},
				{`{"p":{"at":0,"toks":[{"text":"x"}]}}`, "discarded", ""},
				{`{"p":{"at":0,"toks":[]}}`, "discarded", ""},
				{`{"p":null}`, "discarded", ""},
			}
			if name == "parser.eat" {
				cases = []replay{
					{`{"p":{"at":0,"toks":{"backing":[{},{"text":"x"},{},{"text":"tail"}],"offset":1,"len":2,"cap":3}},"s":"x"}`, "ok", "true"},
					{`{"p":{"at":0,"toks":[{"text":"x"},{}]},"s":"y"}`, "ok", "false"},
					{`{"p":{"at":1,"toks":[{"text":"x"},{}]},"s":"x"}`, "ok", "false"},
					{`{"p":{"at":0,"toks":[{}]},"s":""}`, "discarded", ""},
				}
			}
			for _, tc := range cases {
				input, err := property.Replay(tc.input)
				if err != nil {
					t.Fatal(err)
				}
				if o := tr.try(input); o.Kind != tc.kind || o.failed() || o.incomplete != "" || !strings.Contains(o.Result, tc.result) {
					t.Fatalf("%s: %+v", input, o)
				}
			}
		})
	}
	t.Run("reachable diagnostic", func(t *testing.T) {
		dir := t.TempDir()
		write(filepath.Join(dir, "error.go"), `package example
func stop(args ...any) {}
func Validate(x int) int { if x == 0 { stop(x) }; return x }`)
		write(filepath.Join(dir, "error.goverify"), `package example
func Validate(x int) int { unreachable stop ensures result == x }`)
		tr := testWorkers(t, runner, dir, "Validate", true)
		if o := tr.try(property.Case{"x": 0}); o.Kind != "ok" || !o.failed() || o.modelKind != "unreachable" {
			t.Fatalf("reaching a marked statement must fail even if the native helper returns: %+v", o)
		}
	})
}

func TestSentinelHint(t *testing.T) {
	s := load(".", "")
	contract := s.adapter(s.bind("parser.pop")).Contract
	gen := property.NewGenerator(contract, 42)
	var useful, offset int
	for i := range 64 {
		input := gen.Next(i)
		if i%4 == 0 || input["p"] == nil {
			continue
		}
		p := input["p"].(map[string]any)
		var visible []any
		switch toks := p["toks"].(type) {
		case []any:
			visible = toks
		case map[string]any:
			start := toks["offset"].(int)
			visible = toks["backing"].([]any)[start : start+toks["len"].(int)]
			if start > 0 && len(visible) > 0 {
				offset++
			}
		}
		if len(visible) == 0 {
			continue
		}
		if visible[len(visible)-1].(map[string]any)["text"] != "" {
			t.Fatalf("no sentinel in %s", input)
		}
		if visible[p["at"].(int)].(map[string]any)["text"] != "" {
			useful++
		}
	}
	if useful == 0 || offset == 0 {
		t.Fatalf("generated %d pop cases and %d views with offsets", useful, offset)
	}
}
