package main

import (
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestMethodIdentity(t *testing.T) {
	dir := fixture(t, "methods")
	s := load(dir, "")
	take := s.translate("Cursor.Take")
	sig := take.program.Signature
	if sig.Params().Len() != 1 || sig.Params().At(0) != take.program.Method.Signature().Recv() {
		t.Fatal("receiver lost its Go identity")
	}
	if !take.program.Writable() || !reflect.DeepEqual(take.program.Borrows, []ir.Borrow{{Param: 0, Write: true}, {Param: 0, Fields: []int{0}}}) {
		t.Fatal("unexpected borrow paths")
	}
	if !reflect.DeepEqual(take.deps, []dependency{{"Cursor.Current", false}}) {
		t.Fatalf("method linked to %v", take.deps)
	}
	call := take.program.Body.(ir.Call)
	recv := call.Args.Node.(ir.Record).Fields[0]
	if recv.Node.(ir.Deref).Root.Node != ir.Input(0) {
		t.Fatal("value method via pointer must check the implicit dereference")
	}
	expect(t, invalid, "missing function", func() { s.translate("Current") })
	log := projectOutput(t, verified, "generate", dir)
	containsAll(t, log, "generated=5", "(Cursor).Current", "(*Table).Current")
	methods := []string{"Cursor.Current", "Cursor.Take", "Cursor.Count", "Table.Current", "Bookmark.Current"}
	for _, name := range methods {
		dst, proof := s.paths(name)
		containsAll(t, contents(t, filepath.Join(dst, "manifest.json")), `"Function": "`+name+`"`)
		write(proof, name+" unfinished")
	}
	projectOutput(t, verified, "generate", "--func", "(*Table).Current", dir)
	projectOutput(t, verified, "generate", dir)
	for _, name := range methods {
		_, proof := s.paths(name)
		if contents(t, proof) != name+" unfinished" {
			t.Fatal("proof was overwritten", name)
		}
	}
}

func TestReceiverDiagnostics(t *testing.T) {
	for _, tc := range []struct {
		name, fn, ext, from, to string
		code                    int
		why                     string
	}{
		{"pointer mismatch", "Cursor.Take", "goverify", "(c *Cursor) Take", "(c Cursor) Take", invalid, "parameter 1"},
		{"receiver name", "Cursor.Take", "goverify", "(c *Cursor) Take", "(other *Cursor) Take", invalid, "parameter 1"},
		{"empty receiver", "Cursor.Take", "goverify", "(c *Cursor) Take", "() Take", invalid, "one named receiver"},
		{"duplicate method", "Cursor.Take", "goverify", "package methods", "package methods\nfunc (c Cursor) Take() int {}", invalid, "duplicate declaration"},
		{"wrong path", "Cursor.Current", "goverify", "read(c.Tokens)", "read(c.Unknown)", invalid, "invalid field"},
		{"non-resource", "Cursor.Current", "goverify", "read(c.Tokens)", "read(c.Pos.At)", invalid, "invalid container borrow"},
		{"nested write", "Cursor.Current", "goverify", "read(c.Tokens)", "write(c.Tokens)", unsupported, "nested resources"},
		{"no write", "Cursor.Take", "goverify", "write(c)", "read(c)", unsupported, "requires borrows write"},
		{"nested mutation", "Cursor.Take", "go", "c.Pos.At++", "c.Tokens[0]++", unsupported, "shared destination"},
		{"view replacement", "Cursor.Take", "go", "c.Pos.At++", "c.Tokens = c.Tokens[:0]", unsupported, "replacing a field"},
		{"hidden alias", "Cursor.Take", "go", "c.Pos.At++", "a := struct{ C *Cursor }{c}; a.C.Pos.At++", unsupported, "alias"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, "methods")
			edit(t, filepath.Join(dir, "example."+tc.ext), tc.from, tc.to)
			expect(t, tc.code, tc.why, func() { load(dir, "").translate(tc.fn) })
		})
	}
}

func TestMethodCallsAndSafety(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "state.go"), `package state
type State struct { Data struct{ Values []int }; At int }
func (s *State) Read() int { return s.Data.Values[s.At] }
func (s *State) Step(n int) { s.At += n }
func Use(s *State) int { s.Step(1); return s.Read() }
func Local(s State) { s.Step(1) }
type Node struct{ Next *Node }
func (n *Node) NextNode() *Node { return n.Next }`)
	write(filepath.Join(dir, "state.goverify"), `package state
func (s *State) Step(n int) { borrows write(s) requires s != nil }
func (s *State) Read() int { borrows read(s) borrows read(s.Data.Values) }
func Use(s *State) int { borrows write(s) assumes State.Step }`)
	s := load(dir, "")
	s.safety = true
	read := s.translate("State.Read").program
	if !reflect.DeepEqual(read.Borrows, []ir.Borrow{{Param: 0}, {Param: 0, Fields: []int{0, 0}}}) {
		t.Fatal(read.Borrows)
	}
	if got := s.translate("Use").deps; !reflect.DeepEqual(got, []dependency{{"State.Step", true}, {"State.Read", false}}) {
		t.Fatal(got)
	}
	expect(t, unsupported, "address-taking", func() { s.translate("Local") })
	expect(t, unsupported, "recursive data", func() { s.translate("Node.NextNode") })
}

func TestParserMethodProof(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	s := load(".", "")
	c := fixtureChecker(t, s)
	const name = "parser.cur@functional"
	_, proof := s.paths(name)
	user := []byte(contents(t, proof))
	c.prove(s.translate(name), proof, user)
	for _, tc := range []struct{ name, from, to string }{
		{"receiver permission", "borrows read(p)", ""},
		{"slice permission", "borrows read(p.toks)", ""},
		{"one past end", "p.at < len", "p.at <= len"},
		{"wrong token", "result == p.toks", "result != p.toks"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s.override = t.TempDir()
			write(filepath.Join(s.override, "parser.goverify"), strings.Replace(contents(t, "parser.goverify"), tc.from, tc.to, 1))
			expect(t, unproved, "unsolved goals", func() { c.prove(s.translate(name), proof, user) })
		})
	}
}

func TestMethodProjectProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := fixture(t, "methods")
	// Also exercise direct return of a writing method and omitted resource
	// fields in a struct literal. These callers use fresh proof templates.
	write(filepath.Join(dir, "caller.go"), `package methods
func Advance(c *Cursor) int { return c.Take() }
type State struct { Tokens []int; Table map[string]int; Position *Position }
func Zero() State { return State{} }`)
	write(filepath.Join(dir, "caller.goverify"), `package methods
func Advance(c *Cursor) int {
    borrows write(c)
    borrows read(c.Tokens)
    requires c != nil
    requires 0 <= c.Pos.At && c.Pos.At < len(c.Tokens)
    ensures result == old(c.Tokens[c.Pos.At])
    ensures c.Pos.At == old(c.Pos.At) + 1
}
func Zero() State {
    ensures result.Tokens == nil && result.Table == nil && result.Position == nil
}`)
	projectOutput(t, verified, "generate", dir)
	log := projectOutput(t, verified, "check", dir)
	containsAll(t, log, "verified=7", "Borrows read(c.Tokens)", "Borrows write(c)")
	// The zero value of a pointer or map field is nil, so the opposite
	// claim must not prove.
	edit(t, filepath.Join(dir, "caller.goverify"), "result.Position == nil", "result.Position != nil")
	projectOutput(t, verified, "generate", dir)
	log = projectOutput(t, unproved, "check", dir)
	containsAll(t, log, "UNPROVED test.local/fixtures/examples/methods.Zero", "verified=6")
}

func testMethodWorkers(t *testing.T, runner string) {
	t.Helper()
	t.Run("parser.cur", func(t *testing.T) {
		tr := testWorkers(t, runner, ".", "parser.cur@functional", true)
		c, err := property.Replay(`{"p":{"at":0,"toks":{"backing":[{},{"text":"sample"},{}],"offset":1,"len":1,"cap":2}}}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(c); o.Kind != "ok" || o.failed() || !strings.Contains(o.Result, "sample") {
			t.Fatalf("private fields or nested backing lost: %+v", o)
		}
	})
	t.Run("unsafe access", func(t *testing.T) {
		dir := fixture(t, "methods")
		edit(t, filepath.Join(dir, "example.go"), "return c.Tokens[c.Pos.At]", "return c.Tokens[c.Pos.At+1]")
		tr := testWorkers(t, runner, dir, "Cursor.Current", true)
		c, err := property.Replay(`{"c":{"Tokens":[42],"Pos":{"At":0}}}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(c); o.Kind != "panic" {
			t.Fatalf("expected the same failing guard in Go and Lean: %+v", o)
		}
	})
	t.Run("nil range receiver", func(t *testing.T) {
		dir := fixture(t, "methods")
		edit(t, filepath.Join(dir, "example.goverify"), "requires c != nil\n    ensures 0 <= result", "ensures 0 <= result")
		tr := testWorkers(t, runner, dir, "Cursor.Count", true)
		c, err := property.Replay(`{"c":null,"token":0}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(c); o.Kind != "panic" {
			t.Fatalf("range must check the receiver before iteration: %+v", o)
		}
	})
	t.Run("read-only child", func(t *testing.T) {
		dir := fixture(t, "methods")
		edit(t, filepath.Join(dir, "example.go"), "c.Pos.At++", "c.Tokens[c.Pos.At] = 3; c.Pos.At++")
		tr := testWorkers(t, "", dir, "Cursor.Take", false)
		c, err := property.Replay(`{"c":{"Tokens":[42],"Pos":{"At":0}}}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(c); o.Kind != "mutation" {
			t.Fatalf("write access to receiver leaked to backing slice: %+v", o)
		}
	})
}
