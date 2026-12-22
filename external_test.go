package main

import (
	"go/scanner"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// ownPrefix states its own assumption in place of the shipped one.
const ownPrefix = `package external

import str "strings"

extern func str.HasPrefix(text, prefix string) bool {
    ensures result implies len(prefix) <= len(text)
}

func PrefixLength(text, prefix string) int {
    ensures 0 <= result && result <= len(text)
    ensures result == 0 || result == len(prefix)
}
`

func TestExternalBinding(t *testing.T) {
	dir := fixture(t, "external")
	src := load(dir, "")
	a := src.translate("PrefixLength")
	if !reflect.DeepEqual(a.deps, []dependency{{"external strings.HasPrefix", true}}) {
		t.Fatal(a.deps)
	}
	containsAll(t, a.manifest(), `"Name": "external strings.HasPrefix"`, `"Assumed": true`)
	containsAll(t, a.module(), "Meets", "Cmd.call")

	for _, tc := range []struct {
		name, from, to, issue string
		status                int
	}{
		{"wrong package", `"strings"`, `"bytes"`, "direct Go import", invalid},
		{"wrong name", "str.HasPrefix", "str.NoSuch", "exported function", invalid},
		{"wrong parameter", "text, prefix string", "text, prefix int", "parameter 1", invalid},
		{"wrong result", "string) bool", "string) int", "result type", invalid},
		{"unknown alias", "str.HasPrefix", "other.HasPrefix", "unknown import", invalid},
		{"bad body", "ensures result implies", "assumes Foo ensures result implies", "external contracts", invalid},
		{"duplicate", "func PrefixLength", "extern func str.HasPrefix(a,b string) bool {} func PrefixLength", "duplicate external", invalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, "external")
			spec := filepath.Join(dir, "prefix.goverify")
			write(spec, ownPrefix)
			edit(t, spec, tc.from, tc.to)
			expect(t, tc.status, tc.issue, func() { load(dir, "").translate("PrefixLength") })
		})
	}
}

const streamGo = `package stream
import (
	"go/scanner"
	tok "go/token"
)
func More(s *scanner.Scanner) bool {
	_, kind, _ := s.Scan()
	return kind != tok.EOF
}
`
const streamSpec = `package stream
import lex "go/scanner"
import "go/token"
opaque lex.Scanner { Remaining int }
extern func (in *lex.Scanner) Scan() (pos token.Pos, kind token.Token, text string) {
	borrows write(in)
	requires in != nil && in.Remaining >= 0
	ensures in != nil && in.Remaining >= 0
	ensures kind != token.EOF implies in.Remaining < old(in.Remaining)
}
func More(s *lex.Scanner) bool {
	borrows write(s)
	requires s != nil && s.Remaining >= 0
	ensures result implies s.Remaining < old(s.Remaining)
}`

func streamFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "stream.go"), streamGo)
	write(filepath.Join(dir, "stream.goverify"), streamSpec)
	return dir
}

func TestOpaqueModels(t *testing.T) {
	s := load(streamFixture(t), "")
	a := s.translate("More")
	if !a.program.Writable() || len(a.program.Helpers) != 1 || !a.program.Helpers[0].Writable() || a.deps[0].name != "external go/scanner.Scanner.Scan" {
		t.Fatal("scanner write or external dependency lost")
	}
	containsAll(t, a.manifest(), `"Parameter": "s"`, `"Type": "*go/scanner.Scanner"`, `"Remaining int"`)
	state := a.program.Signature.Params().At(0).Type().(*types.Pointer).Elem().Underlying().(*types.Struct)
	if state.NumFields() != 2 || state.Field(0).Name() != "Remaining" || state.Field(1).Name() != "$Scanner" {
		t.Fatal("expected one public observation and hidden state")
	}
	expect(t, unsupported, "cannot construct opaque", func() { s.adapter(a.binding) })
	for _, tc := range []struct {
		name, ext, from, to, issue string
		status                     int
	}{
		{"private implementation", "goverify", "s.Remaining >= 0", "s.ErrorCount >= 0", "contract expression", invalid},
		{"model type", "goverify", "Remaining int", "Remaining []int", "basic type", invalid},
		{"receiver", "goverify", "in *lex.Scanner", "in lex.Scanner", "direct method", invalid},
		{"tuple", "goverify", "kind token.Token", "kind int", "result type", invalid},
		{"default read", "goverify", "borrows write(s)", "", "direct writable", unsupported},
		{"direct field", "go", "_, kind", "_ = s.ErrorCount; _, kind", "opaque pointers", unsupported},
		{"write field", "go", "_, kind", "s.ErrorCount = 0; _, kind", "opaque state", unsupported},
		{"copy", "go", "_, kind", "copy := s; _ = copy; _, kind", "opaque pointers", unsupported},
		{"wrong condition", "goverify", "token.EOF", "token.BadConstant", "contract expression", invalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := streamFixture(t)
			edit(t, filepath.Join(dir, "stream."+tc.ext), tc.from, tc.to)
			expect(t, tc.status, tc.issue, func() { load(dir, "").translate("More") })
		})
	}
}

func TestOpaqueBoundaries(t *testing.T) {
	t.Run("two scanners may alias", func(t *testing.T) {
		dir := streamFixture(t)
		for _, ext := range []string{"go", "goverify"} {
			edit(t, filepath.Join(dir, "stream."+ext), "More(s *", "More(s, other *")
		}
		expect(t, unsupported, "single shared parameter", func() { load(dir, "").translate("More") })
	})
	t.Run("implicit safety", func(t *testing.T) {
		dir := streamFixture(t)
		external, _, _ := strings.Cut(streamSpec, "func More")
		write(filepath.Join(dir, "stream.goverify"), external)
		s := load(dir, "")
		s.safety = true
		expect(t, unsupported, "opaque inputs require", func() { s.translate("More") })
	})
	t.Run("different observations", func(t *testing.T) {
		dir := streamFixture(t)
		write(filepath.Join(dir, "caller.go"), `package stream
import "go/scanner"
func Caller(s *scanner.Scanner) bool { return More(s) }`)
		file := filepath.Join(dir, "caller.goverify")
		write(file, `package stream
import "go/scanner"
opaque scanner.Scanner { Remaining int }
func Caller(s *scanner.Scanner) bool { borrows write(s) }`)
		load(dir, "").translate("Caller")
		edit(t, file, "Remaining", "Other")
		expect(t, unsupported, "incompatible opaque", func() { load(dir, "").translate("Caller") })
	})
}

func TestScanTokens(t *testing.T) {
	for _, tc := range []struct {
		input string
		text  []string
	}{
		{"", []string{""}},
		{"x\ny; z", []string{"x", "y", ";", "z", ""}},
		{"a + 9\n// end", []string{"a", "+", "9", ""}},
	} {
		f := token.NewFileSet().AddFile("input", -1, len(tc.input))
		var sc scanner.Scanner
		sc.Init(f, []byte(tc.input), nil, 0)
		p := scanTokens(&sc, f)
		if p.at != 0 {
			t.Fatalf("unexpected starting index %d", p.at)
		}
		tokens := p.toks
		var text []string
		for i, tok := range tokens {
			if tok.pos.Filename != "input" || i > 0 && tok.pos.Offset < tokens[i-1].pos.Offset {
				t.Fatal(tok.pos)
			}
			text = append(text, tok.text)
		}
		if !reflect.DeepEqual(text, tc.text) || tokens[len(tokens)-1].tok != token.EOF {
			t.Fatalf("scan %q: %+v", tc.input, tokens)
		}
	}
	dir := t.TempDir()
	write(filepath.Join(dir, "broken.goverify"), "package example\n@")
	expect(t, invalid, "illegal character", func() { parseSpec(filepath.Join(dir, "broken.goverify")) })
}

func TestScanSpecBoundaries(t *testing.T) {
	for _, tc := range []struct{ name, input, issue string }{
		{"initial byte", "\xff@", "illegal UTF-8 encoding"},
		{"first scan", "@\x00", "illegal character NUL"},
		{"later scan", "package p\nx /*", "comment not terminated"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, invalid, tc.issue, func() { scanSpec(tc.name, []byte(tc.input)) })
		})
	}
	data := make([]byte, maxSpecBytes+1)
	expect(t, invalid, "byte limit", func() { scanSpec("too large", data) })
	for i := range data {
		data[i] = ' '
	}
	p := scanSpec("at limit", data[:maxSpecBytes])
	if len(p.toks) != 1 || p.cur().tok != token.EOF {
		t.Fatal("expected only the EOF sentinel")
	}
}

func TestExternalProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := fixture(t, "external")
	write(filepath.Join(dir, "caller.go"), `package external
func Bound(s, p string) int { return PrefixLength(s, p) }`)
	write(filepath.Join(dir, "caller.goverify"), `package external
func Bound(s, p string) int {
	assumes PrefixLength
	ensures result >= 0
}`)
	src := load(dir, "")
	src.generate("PrefixLength")
	src.generate("Bound")
	log := projectOutput(t, conditional, "check", dir)
	containsAll(t, log, "CONDITIONAL", "Assumes external strings.HasPrefix (library/strings.goverify)", "Assumes PrefixLength via external strings.HasPrefix", "verified=0 conditional=2")
	spec := filepath.Join(dir, "prefix.goverify")
	write(spec, ownPrefix)
	load(dir, "").generate("PrefixLength")
	load(dir, "").generate("Bound")
	log = projectOutput(t, conditional, "check", dir)
	containsAll(t, log, "verified=0 conditional=2")
	if strings.Contains(log, "library/") {
		t.Fatal("the shipped contract replaced the file's own")
	}
	edit(t, spec, "ensures result implies len(prefix) <= len(text)", "")
	expect(t, invalid, "stale", func() { run([]string{"check", "--func", "PrefixLength", dir}) })
	c := fixtureChecker(t, load(dir, ""))
	expect(t, unproved, "lean Proof", func() {
		c.proveAutomatic(c.src.translate("PrefixLength"))
	})
	edit(t, spec, "string) bool {", "string) bool { requires len(text) > 0 ensures result implies len(prefix) <= len(text)")
	c.src = load(dir, "")
	expect(t, unproved, "lean Proof", func() {
		c.proveAutomatic(c.src.translate("PrefixLength"))
	})
	t.Run("scan progress", func(t *testing.T) {
		src := load(".", "")
		src.override = t.TempDir()
		path := filepath.Join(src.override, "scan.goverify")
		write(path, contents(t, "scan.goverify"))
		write(filepath.Join(src.override, "parser.goverify"), contents(t, "parser.goverify"))
		proof := []byte(contents(t, "proofs/scanTokens.lean"))
		a := src.translate("scanTokens")
		if !reflect.DeepEqual(a.deps, []dependency{{"external go/scanner.Scanner.Scan", true}, {"external go/token.Token.String", true}, {"appendToken@functional", false}, {"external go/token.File.PositionFor", true}}) {
			t.Fatal(a.deps)
		}
		proves(t, "root/scanTokens", func() { c.prove(a, "scanTokens", proof) })
		// The file's own Scan replaces the shipped one. It need not progress.
		edit(t, path, "func scanTokens", `opaque scanner.Scanner { Ready bool Remaining int }
extern func (sc *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string) {
	borrows write(sc)
	requires ready(sc)
	ensures ready(sc)
	ensures kind != token.EOF implies sc.Remaining <= old(sc.Remaining)
	ensures kind == token.EOF implies text == ""
}
func scanTokens`)
		src = load(".", src.override)
		expect(t, unproved, "lean Proof", func() { c.prove(src.translate("scanTokens"), "scanTokens", proof) })
	})
}

func TestExternalCallIdentity(t *testing.T) {
	dir := fixture(t, "external")
	write(filepath.Join(dir, "local.go"), `package external
func HasPrefix(text,prefix string) bool { return false }`)
	write(filepath.Join(dir, "local.goverify"), `package external
func HasPrefix(text,prefix string) bool { ensures !result }`)
	file := filepath.Join(dir, "prefix.go")
	write(file, strings.ReplaceAll(strings.ReplaceAll(contents(t, file), `import "strings"`, `import _ "strings"`), "strings.HasPrefix", "HasPrefix"))
	a := load(dir, "").translate("PrefixLength")
	if !reflect.DeepEqual(a.deps, []dependency{{"HasPrefix", false}}) {
		t.Fatal(a.deps)
	}
}
