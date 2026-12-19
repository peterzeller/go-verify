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
	t.Logf("Production scope includes %d packages, %d files, %d declarations, %d closures, %d initializers, %d generated bodies and %d loops", r.Packages, r.Files, r.Declarations, r.Closures, r.Initializers, r.Generated, r.Loops)
	if testing.Short() {
		return
	}
	out := projectOutput(t, conditional, "check", "--runtime", "--list", ".", "./internal/...")
	containsAll(t, out, fmt.Sprintf("declarations=%d", decls), "unsupported=0 open=0", "Lean checked the runtime model", "CONDITIONAL")
	if strings.Count(out, "Selected ") != len(r.Selected) || strings.Count(out, "Assumes external ") != len(r.Free) {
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
