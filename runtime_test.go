package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	goparser "go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/runtimecheck"
	"golang.org/x/tools/go/packages"
)

// Enumerate production files independently of the checker's patterns. Adding
// a package outside internal/ must fail CI until the self-check includes it.
func production(t *testing.T) (map[string]bool, int, int) {
	t.Helper()
	cmd := exec.Command("go", "list", "-buildvcs=false", "-json", "./...")
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	data, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	d := json.NewDecoder(bytes.NewReader(data))
	files := map[string]bool{}
	packages, decls := 0, 0
	for d.More() {
		var pkg struct {
			Dir     string
			GoFiles []string
		}
		if err := d.Decode(&pkg); err != nil {
			t.Fatal(err)
		}
		root, err := filepath.Abs("examples")
		if err != nil {
			t.Fatal(err)
		}
		if pkg.Dir == root || strings.HasPrefix(pkg.Dir, root+string(filepath.Separator)) {
			continue
		}
		packages++
		for _, file := range pkg.GoFiles {
			path := filepath.Join(pkg.Dir, file)
			files[path] = true
			tree, err := goparser.ParseFile(token.NewFileSet(), path, nil, goparser.SkipObjectResolution)
			if err != nil {
				t.Fatal(err)
			}
			for _, decl := range tree.Decls {
				if _, ok := decl.(*ast.FuncDecl); ok {
					decls++
				}
			}
		}
	}
	return files, packages, decls
}

func TestSelfVerification(t *testing.T) {
	files, count, decls := production(t)
	pkgs := runtimePackages([]string{".", "./internal/..."})
	if len(pkgs) != count {
		t.Fatalf("checked %d of %d production packages", len(pkgs), count)
	}
	for _, pkg := range pkgs {
		for _, name := range pkg.CompiledGoFiles {
			if !files[name] {
				t.Fatalf("unexpected file %s", name)
			}
			delete(files, name)
		}
	}
	if len(files) != 0 {
		t.Fatal("unselected files", files)
	}
	r := runtimecheck.Analyze(pkgs)
	if r.Declarations != decls || r.Initializers != count || len(r.Selected) != decls+r.Closures+r.Generated+r.Initializers {
		t.Fatalf("incomplete scope: declarations %d/%d, initializers %d/%d, selected %d", r.Declarations, decls, r.Initializers, count, len(r.Selected))
	}
	if len(r.Unsupported)+len(r.Open) != 0 {
		t.Fatalf("unsupported %v, open %v", r.Unsupported, r.Open)
	}
	const module = "github.com/peterzeller/go-verify"
	for _, entry := range []string{module + ".main", module + "/internal/property/worker.gvRun"} {
		if !slices.Contains(r.Entries, entry) {
			t.Error("missing entry", entry)
		}
	}
	for _, name := range r.Free {
		if strings.HasPrefix(name, module) {
			t.Error("assumed local implementation", name)
		}
	}
	checkExternals(t, r.Free)
	t.Logf("Production scope includes %d packages, %d files, %d declarations, %d closures, %d initializers, %d generated bodies and %d loops", r.Packages, r.Files, r.Declarations, r.Closures, r.Initializers, r.Generated, r.Loops)
	if testing.Short() {
		return
	}
	out := projectOutput(t, conditional, "check", "--runtime", "--list", ".", "./internal/...")
	// Keep the full set of free contracts visible in verbose CI logs.
	t.Log(out)
	containsAll(t, out, fmt.Sprintf("declarations=%d", decls), "unsupported=0 open=0", "Lean checked the runtime model", "CONDITIONAL")
	var assumptions []string
	for _, line := range strings.Split(out, "\n") {
		if name, ok := strings.CutPrefix(line, "Assumes external "); ok {
			assumptions = append(assumptions, name)
		}
	}
	if strings.Count(out, "Selected ") != len(r.Selected) || !slices.Equal(assumptions, r.Free) {
		t.Fatal("incomplete CLI report")
	}
}

func TestRuntimeProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	installLibrary(dir)
	for _, name := range []string{"Runtime", "RuntimeTests"} {
		write(filepath.Join(dir, name+".lean"), contents(t, filepath.Join("lean", name+".lean")))
		compile(dir, name, unproved)
	}
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/project\n\ngo 1.24.4\n")
	path := filepath.Join(root, "main.go")
	write(path, `package main
func load(xs []int, i int) int {
 if i<0 || i>=len(xs){return 0}
 return xs[i]
}
func main(){_ = load(nil,-1)}
`)
	containsAll(t, projectOutput(t, verified, "check", "--runtime", root), "external=0", "VERIFIED")
	edit(t, path, "i<0 || ", "")
	containsAll(t, projectOutput(t, unproved, "check", "--runtime", root), "UNPROVED", "index")
	write(path, "package main\nfunc main(){go main()}\n")
	containsAll(t, projectOutput(t, unsupported, "check", "--runtime", root), "UNSUPPORTED", "concurrent call")
}

// Exercise the actual linked implementation. Apply all edits to a single
// go/packages overlay and require a distinct diagnostic for each edit.
func TestRuntimeMutations(t *testing.T) {
	edits := []struct{ file, from, to, want string }{
		{"parser.go", "p.at < 0 || p.at >= len(p.toks)", "p.at >= len(p.toks)", ".parser).cur: index"},
		{"scan.go", "if t == token.EOF {", "if t == token.INT {", ".scanTokens: no progress"},
		{"internal/guard/types.go", "if i < 0 || i >= tuple.Len()", "if i >= tuple.Len()", ".Var: go/types.Tuple.At index"},
		{"internal/property/worker/run.go", "if write >= 0 {", "if write >= -1 {", ".gvTry: index"},
	}
	overlay := map[string][]byte{}
	for _, e := range edits {
		path, err := filepath.Abs(e.file)
		if err != nil {
			t.Fatal(err)
		}
		s := contents(t, path)
		if strings.Count(s, e.from) != 1 {
			t.Fatalf("expected one edit site in %s for %s", path, e.from)
		}
		overlay[path] = []byte(strings.Replace(s, e.from, e.to, 1))
	}
	pkgs, err := packages.Load(&packages.Config{
		Mode:       packages.LoadSyntax | packages.NeedModule,
		BuildFlags: []string{"-buildvcs=false"}, Env: append(os.Environ(), "CGO_ENABLED=0"),
		Overlay: overlay,
	}, ".", "./internal/...")
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	r := runtimecheck.Analyze(pkgs)
	if len(r.Unsupported) != 0 {
		t.Fatal(r.Unsupported)
	}
	log := strings.Join(r.Open, "\n")
	for _, e := range edits {
		containsAll(t, log, e.want)
	}
}

func TestRuntimeMissingPackage(t *testing.T) {
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/project\n\ngo 1.24.4\n")
	write(filepath.Join(root, "main.go"), `package main
import "example.org/project/lib"
func main(){lib.Read(nil)}`)
	write(filepath.Join(root, "lib", "lib.go"), `package lib
func Read(p *int) int{return *p}`)
	missing := projectOutput(t, unsupported, "check", "--runtime", root)
	containsAll(t, missing, "local call without a linked body")
	complete := projectOutput(t, unproved, "check", "--runtime", filepath.Join(root, "..."))
	containsAll(t, complete, "packages=2", "example.org/project/lib.Read: nil load")
}

func TestRuntimeInput(t *testing.T) {
	for _, args := range [][]string{
		{"check", "--list", "."},
		{"check", "--runtime", "--func", "main", "."},
		{"check", "--runtime", "--safety", "."},
		{"check", "--runtime", "--spec-dir", "contracts", "."},
	} {
		expect(t, invalid, "--runtime", func() { run(args) })
	}
}

// The reviewed list of unchecked library contracts behind the conditional
// self-check. A new or removed assumption must appear in the diff.
const externalsFile = "testdata/runtime/externals.txt"

func checkExternals(t *testing.T, free []string) {
	t.Helper()
	got := strings.Join(free, "\n") + "\n"
	if os.Getenv("GOVERIFY_UPDATE_EXTERNALS") == "1" {
		if err := os.MkdirAll(filepath.Dir(externalsFile), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(externalsFile, []byte(got), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	data, err := os.ReadFile(externalsFile)
	if err != nil {
		t.Fatal(err)
	}
	if string(data) == got {
		return
	}
	want := strings.Split(strings.TrimSuffix(string(data), "\n"), "\n")
	for _, name := range free {
		if !slices.Contains(want, name) {
			t.Error("new external assumption:", name)
		}
	}
	for _, name := range want {
		if !slices.Contains(free, name) {
			t.Error("external assumption no longer used:", name)
		}
	}
	t.Errorf("%s is out of date. Review the changes, then rerun with GOVERIFY_UPDATE_EXTERNALS=1", externalsFile)
}
