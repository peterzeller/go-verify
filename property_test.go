package main

import (
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
	"github.com/peterzeller/go-verify/internal/property/worker"
)

func testWorkers(t *testing.T, dir *anttProject, path, fn string, compare bool) *testRun {
	t.Helper()
	return testWorkersWith(t, dir, path, fn, compare, nil)
}

// testWorkersWith uses model, if given, to compare with.
func testWorkersWith(t *testing.T, dir *anttProject, path, fn string, compare bool, model modelWorker) *testRun {
	t.Helper()
	src := load(path, "")
	adapter := src.adapter(src.bind(fn))
	var files []string
	for _, f := range src.files {
		files = append(files, filepath.Base(src.pos(f).Filename))
	}
	cmd, err := adapter.Build(t.TempDir(), path, src.pkg.Name(), functionName(fn), files)
	if err != nil {
		t.Fatal(err)
	}
	goWorker, err := property.Start(cmd)
	if err != nil {
		t.Fatalf("native worker: %v", err)
	}
	t.Cleanup(goWorker.Close)
	tr := &testRun{testOptions: testOptions{differential: compare, timeout: 3 * time.Second}, name: fn, src: src, adapter: adapter, goWorker: goWorker}
	if compare {
		if model == nil {
			a := src.translate(fn)
			model = startRunner(a, src.linkHelpers(a, map[string]bool{}), dir)
		}
		tr.modelWorker = model
		t.Cleanup(tr.modelWorker.Close)
	}
	return tr
}

func TestNativeExamples(t *testing.T) {
	needsAntt(t)
	dir := modelProject(t.TempDir())
	t.Run("named inputs", func(t *testing.T) {
		tr := testWorkers(t, dir, namesFixture(t), "Names", true)
		input := property.Case{"world": 1, "initialWorld": 2, "finalWorld": 3, "match": 4, "x": 5, "y": 6, "α": 7}
		if o := tr.try(input); o.Kind != "ok" || o.failed() || o.incomplete != "" {
			t.Fatalf("named inputs and shadowed locals: %+v", o)
		}
	})
	t.Run("imported enum", func(t *testing.T) {
		pkg := t.TempDir()
		write(filepath.Join(pkg, "token.go"), `package example
import tok "go/token"
type gvImported0 int
func End(t tok.Token) bool { return t == tok.EOF }`)
		spec := filepath.Join(pkg, "token.goverify")
		write(spec, `package example
import "go/token"
func End(t token.Token) bool { ensures result == (t == token.EOF) }`)
		tr := testWorkers(t, dir, pkg, "End", true)
		for _, kind := range []int{int(token.EOF), int(token.SEMICOLON)} {
			if o := tr.try(property.Case{"t": kind}); o.Kind != "ok" || o.failed() || o.incomplete != "" {
				t.Fatalf("token %d: %+v", kind, o)
			}
		}
		edit(t, spec, "token.EOF", "token.SEMICOLON")
		bad := testWorkers(t, dir, pkg, "End", true)
		if o := bad.try(property.Case{"t": int(token.EOF)}); o.Kind != "failed" || o.modelKind != "" || o.incomplete != "" {
			t.Fatalf("expected the same failing property in Go and the model: %+v", o)
		}
	})
	testMethodWorkers(t, dir)
	testAdvanceWorkers(t, dir)
	testAllocationWorkers(t, dir)
	testOwnershipWorkers(t, dir)
	testAliasWorkers(t, dir)
	testPointerWorkers(t, dir)
	testFlowWorkers(t, dir)
	proofs, err := filepath.Glob("examples/*/proofs/*.antt")
	for i, proof := range proofs {
		proofs[i] = strings.TrimSuffix(proof, ".antt")
	}
	slices.Sort(proofs)
	if err != nil || len(proofs) < 43 {
		t.Fatal("missing example proofs", err)
	}
	inner := map[string]bool{}      // function literals run as a part of their function
	abstract := map[string]bool{}   // about an interface contract, which nothing can sample
	nativeOnly := map[string]bool{} // the workers can't exchange an input or result
	shared := map[string]bool{}     // package variables, which a test can't choose
	for _, proof := range proofs {
		pkg := filepath.Dir(filepath.Dir(proof))
		name := filepath.Base(proof)
		if pkg == filepath.Join("examples", "external") {
			continue
		}
		src := load(pkg, "")
		src.packageStart() // registers its function
		if fn := src.functions[name]; fn != nil && fn.lit == nil && (len(src.globals(fn)) > 0 || fn == src.start) {
			shared[proof] = true
			continue
		} else if fn == nil && len(src.interfaces().order) > 0 {
			abstract[proof] = true
			continue
		} else if fn.lit != nil {
			inner[proof] = true
			continue
		}
		if c := src.translate(name).program.Contract; ir.UsesInterfaces(c.Pre) || ir.UsesInterfaces(c.Post) {
			abstract[proof] = true
			continue
		}
		if unserializedIn(src.bind(name).sig) != nil {
			nativeOnly[proof] = true
			continue
		}
	}
	for _, proof := range proofs {
		if inner[proof] {
			continue
		}
		pkg := filepath.Dir(filepath.Dir(proof))
		name := filepath.Base(proof)
		t.Run(filepath.Base(pkg)+"/"+name, func(t *testing.T) {
			t.Parallel()
			if shared[proof] {
				expect(t, unsupported, "native property testing can't", func() { run([]string{"test", "--func", name, pkg}) })
				return
			}
			if abstract[proof] {
				expect(t, unsupported, "what an interface contract says", func() {
					src := load(pkg, "")
					b := src.bind(name)
					src.adapter(b)
				})
				return
			}
			if filepath.Base(pkg) == "pointers" && name == "Swap" {
				t.Skip("the worker supports one written parameter")
			}
			if filepath.Base(pkg) == "pointers" && name == "Count" {
				t.Skip("generated bounds exceed the time limit, see testPointerWorkers")
			}
			compare := !nativeOnly[proof]
			if pkg == filepath.Join("examples", "external") {
				// Exercise the real Go implementation and require a clear
				// refusal to substitute a contract for an executable body.
				src := load(pkg, "")
				expect(t, unsupported, "no concrete implementation", func() {
					src.linkHelpers(src.translate(name), map[string]bool{})
				})
				compare = false
			}
			if src := load(pkg, ""); src.reachesInterface(src.functions[name], map[*function]bool{}) {
				expect(t, unsupported, "can't run the interface method", func() {
					src.linkHelpers(src.translate(name), map[string]bool{})
				})
				compare = false
			}
			if name == "Factorial" {
				// The model runs a program, and a call as the program of the
				// callee. A recursive one has no end.
				src := load(pkg, "")
				expect(t, unsupported, "recursive helper Factorial.fact", func() {
					src.linkHelpers(src.translate(name), map[string]bool{})
				})
				compare = false
			}
			tr := testWorkers(t, modelProject(t.TempDir()), pkg, name, compare)
			generator := property.NewGenerator(tr.adapter.Contract, 42)
			admitted := 0
			for i := range 18 {
				c := generator.Next(i)
				o := tr.try(c)
				if o.Kind == "discarded" && !o.failed() {
					continue
				}
				if o.failed() || o.Kind != "ok" {
					t.Fatalf("case %s: %+v", c, o)
				}
				// The model can't evaluate every contract, only Go can.
				if !nativeOnly[proof] && o.incomplete != "" && len(tr.adapter.Skipped) == 0 && ir.Executable(tr.src.translate(name).program.Contract.Post) {
					t.Fatalf("case %s: %s", c, o.incomplete)
				}
				admitted++
			}
			if t := generator.NilOnly(); admitted == 0 && t != nil {
				return // the contract asks for a value that no input has
			}
			if admitted == 0 {
				t.Fatal("no admitted cases")
			}
		})
	}
	t.Run("native widths", func(t *testing.T) {
		// The verifier controls the worker's target even when started from
		// a shell configured to cross-compile.
		t.Setenv("GOARCH", "arm")
		pkg := t.TempDir()
		write(filepath.Join(pkg, "widths.go"), `package example
func Wide(x int, y uint, p uintptr, narrow int32) int {
 if x == 4294967296 && y + 1 == 0 && p + 1 == 0 && narrow + 1 < 0 {
  return x
 }
 return 0
}`)
		write(filepath.Join(pkg, "widths.goverify"), `package example
func Wide(x int, y uint, p uintptr, narrow int32) int {
 requires x == 4294967296 && y == 18446744073709551615 && p == 18446744073709551615 && narrow == 2147483647
 ensures result == 4294967296
}`)
		tr := testWorkers(t, dir, pkg, "Wide", true)
		c, err := property.Replay(`{"x":4294967296,"y":18446744073709551615,"p":18446744073709551615,"narrow":2147483647}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(c); o.Kind != "ok" || o.Result != "4294967296" || o.modelKind != "" || o.incomplete != "" {
			t.Fatalf("machine or explicit width mismatch: %+v", o)
		}
	})
}

func TestPropertySpecEdits(t *testing.T) {
	if testing.Short() {
		t.Skip("native worker")
	}
	dir := fixture(t, "ranged")
	spec := filepath.Join(dir, "example.goverify")
	edit(t, spec, "m <= x", "m >= x")
	tr := testWorkers(t, nil, dir, "Min", false)
	c := property.Case{"xs": []any{3, 5, 9, 1, 1}}
	fails := func(c property.Case) bool { return tr.try(c).Kind == "failed" }
	if !fails(c) {
		t.Fatal("false contract accepted")
	}
	c = property.Minimize(c, fails)
	o := tr.try(c)
	if len(c["xs"].([]any)) != 2 || !strings.Contains(o.Detail, "witness x") || !strings.Contains(o.Detail, ">=") {
		t.Fatal(c, o)
	}
	replay, err := property.Replay(c.String())
	if err != nil || tr.try(replay).Detail != o.Detail {
		t.Fatal("replay", err)
	}
	if _, err := os.Stat(filepath.Join(dir, ".goverify")); !os.IsNotExist(err) {
		t.Fatal("unexpected proof artifacts")
	}
}

func TestPropertyDiagnostics(t *testing.T) {
	if testing.Short() {
		t.Skip("native worker")
	}
	tests := []struct{ name, pre, post, input, want string }{
		{"panic", "", "true", "null", "panic"},
		{"unsafePre", "requires xs[0] > 1", "true", "[]", "unsafe-pre"},
		{"shortCircuit", "requires len(xs)>0 && xs[0]>1", "true", "[]", "discarded"},
		{"unsafePost", "", "xs[1]==result", "[0]", "unsafe-post"},
		{"existsMustBeSafe", "", "exists i in xs {xs[i] == 0}", "[0,2]", "unsafe-post"},
		{"missingWitness", "", "exists x in xs {x < result}", "[0,2]", "failed"},
		{"admitted", "requires len(xs)>0", "result == xs[0]", "[3,2,1]", "ok"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, "first")
			write(filepath.Join(dir, "example.goverify"), "package example\nfunc First(xs []int) int { borrows read(xs) "+tc.pre+" ensures "+tc.post+" }")
			tr := testWorkers(t, nil, dir, "First", false)
			c, err := property.Replay(`{"xs":` + tc.input + "}")
			if err != nil {
				t.Fatal(err)
			}
			if o := tr.try(c); o.Kind != tc.want {
				t.Fatal(o)
			}
		})
	}
	t.Run("weak", func(t *testing.T) {
		dir := fixture(t, "ranged")
		write(filepath.Join(dir, "example.goverify"), `package example
func Min(xs []int) int {
    requires len(xs)>0
    borrows read(xs)
    ensures forall x in xs { result <= x }
    ensures len(xs)==42 implies result==0
}`)
		tr := testWorkers(t, nil, dir, "Min", false)
		tr.strength = true
		o := tr.try(property.Case{"xs": []any{0}})
		if o.Kind != "ok" || o.Alternative != "-1" || len(o.Triggered) != 0 || len(tr.adapter.Implications) != 1 {
			t.Fatal(o)
		}
	})
	t.Run("wrap", func(t *testing.T) {
		dir := fixture(t, "overflow")
		write(filepath.Join(dir, "example.goverify"), "package example\nfunc Next(x int) int { ensures result > x }")
		tr := testWorkers(t, nil, dir, "Next", false)
		// The old 32-bit maximum is now an ordinary input.
		if got := tr.try(property.Case{"x": 2147483647}); got.Kind != "ok" || got.Result != "2147483648" {
			t.Fatalf("premature wrap: %+v", got)
		}
		o := tr.try(property.Case{"x": int64(9223372036854775807)})
		if o.Kind != "failed" || o.Result != "-9223372036854775808" {
			t.Fatal(o)
		}
	})
	t.Run("empty domain", func(t *testing.T) {
		dir := fixture(t, "first")
		edit(t, filepath.Join(dir, "example.goverify"), "requires len(xs) > 0", "requires len(xs)>0 requires len(xs)==0")
		if run([]string{"test", "--func", "First", "--cases", "8", dir}) != inconclusive {
			t.Fatal("empty domain reported success")
		}
	})
	t.Run("higher-order premise", func(t *testing.T) {
		dir := fixture(t, "higher")
		edit(t, filepath.Join(dir, "example.goverify"), "requires len(xs)", "requires forall P func(int) bool { all(xs, P) } requires len(xs)")
		if run([]string{"test", "--func", "First", dir}) != inconclusive {
			t.Fatal("skipped premise reported success")
		}
	})
	t.Run("nonterminating", func(t *testing.T) {
		dir := fixture(t, "first")
		edit(t, filepath.Join(dir, "example.go"), "return xs[0]", "for {}")
		expect(t, inconclusive, "time limit", func() { run([]string{"test", "--func", "First", "--timeout", "500ms", "--case", `{"xs":[1]}`, dir}) })
	})
}

func TestDiffFaults(t *testing.T) {
	needsAntt(t)
	dir := modelProject(t.TempDir())
	t.Run("string snapshot", func(t *testing.T) {
		pkg := t.TempDir()
		write(filepath.Join(pkg, "view.go"), `package view
func Snapshot(xs []byte) string { s := string(xs); xs[0] = 0; return s }`)
		write(filepath.Join(pkg, "view.goverify"), `package view
func Snapshot(xs []byte) string {
    borrows write(xs)
    requires len(xs) > 0
    ensures result == old(string(xs))
    ensures xs[0] == 0
}`)
		tr := testWorkers(t, dir, pkg, "Snapshot", true)
		o := tr.try(property.Case{"xs": []any{255, 0, 65}})
		if o.Kind != "ok" || o.failed() || o.incomplete != "" {
			t.Fatalf("%+v", o)
		}
	})
	t.Run("map length after write", func(t *testing.T) {
		pkg := t.TempDir()
		write(filepath.Join(pkg, "insert.go"), `package example
func Insert(m map[string]int, key string) int { m[key] = 1; return len(m) }`)
		write(filepath.Join(pkg, "insert.goverify"), `package example
func Insert(m map[string]int, key string) int {
    borrows write(m)
    requires m != nil
    ensures result == len(m)
    ensures old(key in m) implies result == old(len(m))
    ensures !old(key in m) implies result == old(len(m)) + 1
}`)
		tr := testWorkers(t, dir, pkg, "Insert", true)
		for _, key := range []string{"new", "existing"} {
			o := tr.try(property.Case{"m": map[string]any{"existing": 2}, "key": key})
			if o.Kind != "ok" || o.failed() || o.incomplete != "" {
				t.Fatalf("%s: %+v", key, o)
			}
		}
	})
	t.Run("omitted write", func(t *testing.T) {
		pkg := fixture(t, "values")
		edit(t, filepath.Join(pkg, "example.goverify"), "ensures p.X == old(p.X) + delta", "ensures true")
		tr := testWorkers(t, dir, pkg, "Move", false)
		a := tr.src.translate("Move")
		// Deliberately model a translator that drops the store. Both
		// implementations satisfy the weakened property on this input.
		a.program.Body = ir.Return{Result: record(nil)}
		tr.modelWorker = startRunner(a, tr.src.linkHelpers(a, map[string]bool{}), dir)
		t.Cleanup(tr.modelWorker.Close)
		tr.differential = true
		o := tr.try(property.Case{"p": map[string]any{"X": 10, "Y": 20}, "delta": 5})
		if o.Kind != "ok" || !strings.Contains(o.model, "SEMANTIC MISMATCH") {
			t.Fatalf("missed omitted write: %+v", o)
		}
	})
	for _, test := range []struct{ name, from, to, issue string }{
		{"invariant", "invariant 1 <= i && i <= len(xs)", "invariant i == 1", "invariant"},
		{"measure", "decreases integer(len(xs)) - i", "decreases len(xs)", "decreases"},
	} {
		t.Run(test.name, func(t *testing.T) {
			pkg := fixture(t, "indexed")
			edit(t, filepath.Join(pkg, "example.goverify"), test.from, test.to)
			tr := testWorkers(t, dir, pkg, "Min", true)
			o := tr.try(property.Case{"xs": []any{2, 1}})
			if o.Kind != "ok" || o.modelKind != test.issue || !strings.Contains(o.model, "after 1") {
				t.Fatalf("%+v", o)
			}
		})
	}
	t.Run("both", func(t *testing.T) {
		pkg := fixture(t, "first")
		edit(t, filepath.Join(pkg, "example.goverify"), "requires len(xs) > 0", "")
		tr := testWorkers(t, dir, pkg, "First", true)
		if o := tr.try(property.Case{"xs": nil}); o.Kind != "panic" || o.modelKind != "" {
			t.Fatal(o)
		}
	})
}

func TestWorkerProtocol(t *testing.T) {
	run := testRun{adapter: &property.Adapter{Clauses: []property.Clause{{Pre: true}, {Pre: false}}}}
	for _, reply := range []worker.GVReply{
		{Kind: "discarded", Clause: 0},
		{Kind: "unsafe-pre", Clause: 0},
		{Kind: "failed", Clause: 1},
		{Kind: "unsafe-post", Clause: 1},
		{Kind: "mutation", Clause: -1},
		{Kind: "panic", Clause: -1},
		{Kind: "ok", Clause: -1},
	} {
		run.validate(reply)
	}
	for _, reply := range []worker.GVReply{
		{Kind: "discarded", Clause: -1},
		{Kind: "discarded", Clause: 1},
		{Kind: "failed", Clause: 4},
		{Kind: "failed", Clause: 0},
		{Kind: "unsafe-post", Clause: 0},
		{Kind: "ok", Clause: 1},
		{Kind: "fake", Clause: -1},
	} {
		if d := diagnose(func() { run.validate(reply) }); d.status != failure {
			t.Errorf("%+v produced %+v", reply, d)
		}
	}
	for _, i := range []int{-1, 1, 100} {
		if d := diagnose(func() { tally([]int{0}, i) }); d.status != failure {
			t.Errorf("tally index %d produced %+v", i, d)
		}
	}
}
