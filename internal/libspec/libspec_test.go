package libspec

import (
	"go/types"
	"slices"
	"strings"
	"testing"
	"testing/fstest"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/packages"
)

func build(t *testing.T) map[string]*types.Package {
	t.Helper()
	pkgs, err := packages.Load(&packages.Config{Mode: packages.NeedTypes | packages.NeedImports | packages.NeedDeps | packages.NeedName},
		"go/types", "go/token", "slices", "fmt", "context")
	if err != nil || packages.PrintErrors(pkgs) != 0 {
		t.Fatal(err)
	}
	out := map[string]*types.Package{}
	packages.Visit(pkgs, nil, func(p *packages.Package) { out[p.PkgPath] = p.Types })
	return out
}

func load(t *testing.T, all map[string]*types.Package, files map[string]string) (*ir.Library, []string) {
	t.Helper()
	fsys := fstest.MapFS{}
	for name, src := range files {
		fsys["specs/"+name] = &fstest.MapFile{Data: []byte(src)}
	}
	return LoadFS(fsys, "specs", all)
}

func TestValid(t *testing.T) {
	all := build(t)
	lib, errs := load(t, all, map[string]string{
		"go/types.goverify": `package types

import "go/token"
import "iter"

// Tuples and their variables come from the type checker.
unchecked func (t *Tuple) Len() int {
    ensures result == len(t.vars) && 0 <= result
}

unchecked func (t *Tuple) At(i int) *Var {
    requires 0 <= i && i < len(t.vars)
    ensures result != nil
}

unchecked func (Type) Underlying() Type {
    ensures result != nil
}

unchecked func (obj *object) Pos() token.Pos {
}

unchecked func (s *Struct) Fields() iter.Seq[*Var] {
    ensures iterator(result) && forall v in result { v != nil }
}

unchecked type Struct struct {
    invariant forall f in fields { f != nil }
}

unchecked type Type interface {
    invariant comparable
    invariant populated
}
`,
		"slices.goverify": `package slices

import "iter"

unchecked func Chunk[Slice ~[]E, E any](s Slice, n int) iter.Seq[Slice] {
    requires 0 < n
    ensures iterator(result)
}
`,
		"fmt.goverify": `package fmt

import "io"

unchecked func Sprintf(format string, a ...any) string {
    calls String, Error, Format, GoString
    recovers String, Error, Format, GoString
}

unchecked func Fscan(r io.Reader, a ...any) (n int, err error) {
    writes a
    retains r
    calls any
}
`,
		"context.goverify": `package context

import "time"

unchecked func WithTimeout(parent Context, timeout time.Duration) (ctx Context, cancel CancelFunc) {
    ensures cancel != nil
}
`,
	})
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	names := map[string]*ir.LibraryFunction{}
	for _, f := range lib.Functions {
		names[f.Name] = f
	}
	for _, want := range []string{"go/types.Tuple.Len", "go/types.Tuple.At", "go/types.Type.Underlying",
		"go/types.object.Pos", "go/types.Struct.Fields", "slices.Chunk", "fmt.Sprintf", "context.WithTimeout"} {
		if names[want] == nil {
			t.Error("missing", want)
		}
	}
	at := names["go/types.Tuple.At"]
	if at == nil || len(at.Requires) != 2 || len(at.Ensures) != 1 {
		t.Fatalf("wrong clauses for At: %+v", at)
	}
	// 0 <= i, then i < len(t.vars) with the receiver as operand zero.
	upper := at.Requires[1].Condition
	if upper == nil || upper.Test != ir.Less || upper.X.Of.Index != 1 || !upper.Y.Length || len(upper.Y.Fields) != 1 || upper.Y.Of.Index != 0 {
		t.Fatalf("wrong bound %+v", upper)
	}
	// A specification starts from no effects.
	if pos := names["go/types.object.Pos"]; pos == nil || pos.Writes != nil || pos.Retains != nil || pos.Calls.Any || len(pos.Calls.Methods)+len(pos.Calls.Params) != 0 {
		t.Fatalf("wrong effects %+v", pos)
	}
	if scan := names["fmt.Fscan"]; scan == nil || !slices.Equal(scan.Writes, []int{1}) || !slices.Equal(scan.Retains, []int{0}) || !scan.Calls.Any {
		t.Fatalf("wrong effects %+v", scan)
	}
	if fields := names["go/types.Struct.Fields"]; fields == nil || len(fields.Ensures) != 2 || !fields.Ensures[1].Fact.Elements {
		t.Fatal("missing element fact")
	}
	if cancel := names["context.WithTimeout"]; cancel == nil || !cancel.Ensures[0].Fact.Condition.X.Of.Result || cancel.Ensures[0].Fact.Condition.X.Of.Index != 1 {
		t.Fatal("wrong named result")
	}
	var typ, st *ir.LibraryType
	for _, x := range lib.Types {
		switch x.Name {
		case "go/types.Type":
			typ = x
		case "go/types.Struct":
			st = x
		}
	}
	if typ == nil || !typ.Comparable || !typ.Populated || st == nil || len(st.Invariants) != 1 || !st.Invariants[0].Elements {
		t.Fatalf("wrong type specs %+v %+v", typ, st)
	}
}

func TestInvalid(t *testing.T) {
	all := build(t)
	for name, c := range map[string]struct{ file, src, want string }{
		"result type":     {"go/types", "unchecked func (t *Tuple) Len() uint {\n}", "signature differs"},
		"parameter":       {"go/types", "unchecked func (t *Tuple) At(i int64) *Var {\n}", "signature differs"},
		"receiver":        {"go/types", "unchecked func (t Tuple) Len() int {\n}", "receiver differs"},
		"missing":         {"go/types", "unchecked func (t *Tuple) Size() int {\n}", "has no method Size"},
		"promoted":        {"go/types", "unchecked func (v *Var) Pos() token.Pos {\n}", "has no method Pos"},
		"variadic":        {"fmt", "unchecked func Sprintf(format string, a []any) string {\n}", "signature differs"},
		"constraint":      {"slices", "unchecked func Chunk[Slice []E, E any](s Slice, n int) iter.Seq[Slice] {\n}", "constraint"},
		"nil integer":     {"go/types", "unchecked func (t *Tuple) Len() int {\n    ensures result != nil\n}", "nil compares"},
		"unknown":         {"go/types", "unchecked func (t *Tuple) Len() int {\n    ensures size >= 0\n}", "unknown operand"},
		"clause":          {"go/types", "unchecked func (t *Tuple) Len() int {\n    terminates\n}", "unknown clause"},
		"field":           {"go/types", "unchecked func (t *Tuple) Len() int {\n    ensures result == len(t.items)\n}", "no field items"},
		"package name":    {"slices", "package sort\n", "is named slices"},
		"forall":          {"go/types", "unchecked type Struct struct {\n    invariant forall f in fields { f == nil }\n}", "expected !="},
		"nilable value":   {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    nilable i\n}", "function parameter"},
		"calls value":     {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    calls i\n}", "calls names"},
		"writes none":     {"go/types", "unchecked func (t *Tuple) Len() int {\n    writes none\n}", "is the default"},
		"calls none":      {"go/types", "unchecked func (t *Tuple) Len() int {\n    calls none\n}", "is the default"},
		"writes result":   {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    writes result\n}", "names parameters"},
		"retains unknown": {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    retains x\n}", "names parameters"},
		"twice":           {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    writes t\n    writes i\n}", "duplicate writes"},
		"requires result": {"go/types", "unchecked func (t *Tuple) At(i int) *Var {\n    requires result != nil\n}", "compares arguments"},
	} {
		t.Run(name, func(t *testing.T) {
			src := c.src
			if !strings.HasPrefix(src, "package") {
				pkg := c.file[strings.LastIndex(c.file, "/")+1:]
				src = "package " + pkg + "\n\nimport \"go/token\"\n\n" + src + "\n"
				if c.file == "slices" {
					src = "package " + pkg + "\n\nimport \"iter\"\n\n" + c.src + "\n"
				} else if c.file != "go/types" {
					src = "package " + pkg + "\n\n" + c.src + "\n"
				}
			}
			_, errs := load(t, all, map[string]string{c.file + ".goverify": src})
			if len(errs) != 1 || !strings.Contains(errs[0], c.want) {
				t.Fatalf("got %v, want %q", errs, c.want)
			}
		})
	}
}

// A specification of a package outside the build is not an error.
func TestSkipsUnknownPackages(t *testing.T) {
	_, errs := load(t, build(t), map[string]string{"example.org/none.goverify": "package none\nunchecked nonsense"})
	if len(errs) != 0 {
		t.Fatal(errs)
	}
}

// A package known only from the export data of another one may lack
// declared objects. The program cannot reach those, so its file is skipped.
func TestSkipsIncompletePackages(t *testing.T) {
	all := build(t)
	all["example.org/partial"] = types.NewPackage("example.org/partial", "partial")
	_, errs := load(t, all, map[string]string{"example.org/partial.goverify": "package partial\n\nunchecked func Missing() {\n}\n"})
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	all["example.org/partial"].MarkComplete()
	if _, errs := load(t, all, map[string]string{"example.org/partial.goverify": "package partial\n\nunchecked func Missing() {\n}\n"}); len(errs) != 1 || !strings.Contains(errs[0], "is not a function") {
		t.Fatal(errs)
	}
}
