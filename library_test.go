package main

import (
	"go/types"
	"io/fs"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/libspec"
	"golang.org/x/tools/go/packages"
)

// shippedPackages type-checks every package that has a shipped contract.
func shippedPackages(t *testing.T) map[string]*types.Package {
	t.Helper()
	var paths []string
	if err := fs.WalkDir(libraryFiles, "library", func(name string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() {
			path, ok := strings.CutSuffix(strings.TrimPrefix(name, "library/"), ".goverify")
			if !ok {
				t.Errorf("unexpected file %s", name)
			}
			paths = append(paths, path)
		}
		return err
	}); err != nil {
		t.Fatal(err)
	}
	out := map[string]*types.Package{}
	for _, p := range loadBuild(t.TempDir(), packages.LoadTypes, paths) {
		if len(p.Errors) != 0 || !p.Types.Complete() {
			t.Fatal(p.PkgPath, p.Errors)
		}
		out[p.PkgPath] = p.Types
	}
	if len(out) != len(paths) {
		t.Fatalf("loaded %d of %d packages", len(out), len(paths))
	}
	return out
}

// TestShippedContracts resolves every declaration, since a check resolves
// only the ones that a program uses. The older specification files must not
// describe the same function a second time.
func TestShippedContracts(t *testing.T) {
	pkgs := shippedPackages(t)
	old, errs := libspec.Load(pkgs)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	lib := newLibrary()
	for path, pkg := range pkgs {
		f := lib.file(pkg)
		x := &f.spec.imports
		if len(x.contracts) == 0 {
			t.Errorf("%s declares no function", path)
		}
		for _, decl := range x.contracts {
			f.src.declareExternal(f.spec, decl)
		}
		if len(x.models) != len(x.opaques) {
			t.Errorf("%s: unresolved opaque type", path)
		}
		for fn := range x.names {
			if old.Functions[fn] != nil {
				t.Errorf("%s is specified twice", fn.FullName())
			}
		}
	}
}

const shippedGo = `package shipped

import (
	"strconv"
	"strings"
)

func Key(line string) string {
	key, _, found := strings.Cut(line, "=")
	if !found {
		return ""
	}
	return strings.TrimSpace(key)
}

func Render(n int64, base int) string { return strconv.FormatInt(n, base) }

func Count(s string) int { return strings.Count(s, "x") }

func Double(s string) string { return strings.Repeat(s, 2) }

func Label(n int) string { return "loop " + strconv.Itoa(n) }

func First(text string) string { return strings.Split(text, ",")[0] }

func Word(text string) string { return strings.Fields(text)[0] }
`

func shippedFixture(t *testing.T, spec string) string {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "shipped.go"), shippedGo)
	if spec != "" {
		write(filepath.Join(dir, "shipped.goverify"), "package shipped\n"+spec)
	}
	return dir
}

func TestShippedBinding(t *testing.T) {
	t.Run("no declaration", func(t *testing.T) {
		s := load(shippedFixture(t, ""), "")
		s.safety = true
		a := s.translate("Key")
		if len(a.deps) != 2 || a.deps[0] != (dependency{"external strings.Cut", true}) || a.deps[1] != (dependency{"external strings.TrimSpace", true}) {
			t.Fatal(a.deps)
		}
		containsAll(t, strings.Join(a.sites, "\n"), "assumes external strings.Cut (library/strings.goverify) at ")
		containsAll(t, a.manifest(), `"Name": "external strings.Cut"`, `"Assumed": true`)
	})
	t.Run("own contract wins", func(t *testing.T) {
		s := load(shippedFixture(t, `import "strings"
extern func strings.TrimSpace(s string) string { ensures len(result) <= len(s) }
func Key(line string) string {}`), "")
		a := s.translate("Key")
		sites := strings.Join(a.sites, "\n")
		containsAll(t, sites, "assumes external strings.Cut (library/strings.goverify)", "assumes external strings.TrimSpace at ")
	})
	t.Run("missing contract", func(t *testing.T) {
		s := load(shippedFixture(t, "func Count(s string) int {}"), "")
		expect(t, unsupported, "missing extern func contract for strings.Count", func() { s.translate("Count") })
	})
	for _, tc := range []struct{ name, spec, issue string }{
		{"unqualified function", "extern func Cut(s string) string {}", "qualified imported function"},
		{"unqualified receiver", "extern func (s Key) Cut() string {}", "qualified imported function"},
		{"unqualified opaque", "opaque Scanner {}", "opaque requires an imported type"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, invalid, tc.issue, func() { load(shippedFixture(t, tc.spec+"\nfunc Key(line string) string {}"), "").translate("Key") })
		})
	}
}

// A caller must establish the precondition of a shipped contract.
func TestShippedProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct {
		name, fn, spec string
		status         int
	}{
		{"implicit safety", "Key", "", verified},
		{"valid base", "Render", "func Render(n int64, base int) string { requires base == 10 }", verified},
		{"any base", "Render", "func Render(n int64, base int) string { requires base > 0 }", unproved},
		{"bounded length", "Double", "func Double(s string) string { requires len(s) < 1000 }", verified},
		{"bounded result", "Label", "func Label(n int) string { ensures len(result) <= 25 }", verified},
		{"tighter result", "Label", "func Label(n int) string { ensures len(result) <= 24 }", unproved},
		{"new slice", "First", "func First(text string) string {}", verified},
		{"possibly empty slice", "Word", "func Word(text string) string {}", unproved},
		{"unstated result", "Key", "func Key(line string) string { ensures len(result) <= len(line) }", unproved},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := load(shippedFixture(t, tc.spec), "")
			s.safety = tc.spec == ""
			c := fixtureChecker(t, s)
			issue := ""
			if tc.status == unproved {
				issue = "lean Proof"
			}
			expect(t, tc.status, issue, func() { c.proveAutomatic(s.translate(tc.fn)) })
		})
	}
}
