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
	"regexp"
	"strings"
	"testing"
)

// Exercise the actual project driver without writing implicit proofs into
// the checkout. Count declarations independently of the verifier's loader.
func TestSelfVerification(t *testing.T) {
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	root := t.TempDir()
	copyFile := func(path string) {
		write(filepath.Join(root, path), contents(t, path))
	}
	copyFile("go.mod")
	copyFile("go.sum")
	cmd := exec.Command("go", "list", "-json", ".", "./internal/...")
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	out, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	packages, declarations := 0, 0
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var pkg struct {
			Dir                 string
			GoFiles, EmbedFiles []string
		}
		if err := dec.Decode(&pkg); err != nil {
			t.Fatal(err)
		}
		dir, err := filepath.Rel(cwd, pkg.Dir)
		if err != nil {
			t.Fatal(err)
		}
		packages++
		starts := false // whether Go runs code to initialize the package
		for _, file := range pkg.GoFiles {
			path := filepath.Join(dir, file)
			copyFile(path)
			tree, err := goparser.ParseFile(token.NewFileSet(), path, nil, goparser.SkipObjectResolution)
			if err != nil {
				t.Fatal(err)
			}
			for _, decl := range tree.Decls {
				switch f := decl.(type) {
				case *ast.FuncDecl:
					declarations++
					starts = starts || f.Recv == nil && f.Name.Name == "init"
					if f.Name.Name == "_" {
						continue
					}
				case *ast.GenDecl:
					if f.Tok != token.VAR {
						continue
					}
					for _, spec := range f.Specs {
						starts = starts || len(spec.(*ast.ValueSpec).Values) > 0
					}
				}
				for node := range ast.Preorder(decl) {
					if _, ok := node.(*ast.FuncLit); ok {
						declarations++
					}
				}
			}
		}
		if starts {
			declarations++
		}
		for _, file := range pkg.EmbedFiles {
			copyFile(filepath.Join(dir, file))
		}
		for _, pattern := range []string{"?*.goverify", "proofs/*.*", "proofs/Lemmas/*"} {
			files, err := filepath.Glob(filepath.Join(dir, pattern))
			if err != nil {
				t.Fatal(err)
			}
			for _, path := range files {
				copyFile(path)
			}
		}
	}
	// Track identities so adding an easy proof cannot mask a regression.
	required := []string{
		".(destination).blank", ".isLiteral", ".(*anttModel).Close", ".specKey", ".(*parser).cur",
		".(*parser).pop", ".(*parser).eat", ".(*parser).want", ".appendToken", ".(observation).failed",
		".isReturn", ".inside", ".topLevel", ".record", ".project", ".zero", "/internal/ir.GoSizes", "/internal/ir.IsTuple",
		"/internal/property.index", "/internal/property/worker.gvBool", "/internal/property/worker.gvIntegers", ".newLibrary", "/internal/antt.(term).isEmpty", "/internal/guard.(Problem).Error",
		".(param).lexeme", ".sentinel", "/internal/antt.sameBox", "/internal/ir.newFinder", "/internal/antt.newDefinitions", ".visit",
		".arithmeticOp", "/internal/property.call", ".isLoop", ".isSwitch", ".elementAt",
		"/internal/antt.orSame", ".isDeclaration", ".(*valueBuilder).checked",
	}
	for _, node := range strings.Fields(`
		Skip Reject Block Assign If Check Return Break Continue Loop
		Range Store Bind Call New NewMap Make Append Copy Bytes Visit Start Locking StartTask WaitTasks`) {
		required = append(required, "/internal/ir.("+node+").command")
	}
	for _, node := range strings.Fields(`
		Old Bound AnyFunction FunctionOf Lambda Invoke Recursion Choice Own Part Let SizeOf SameElement Quantifier
		Member ToNatural ContentsFrom ContentsLit ContentsOp ContentsSize ContentsAt ContentsSlice ContentsWith Mathematical
		MathBinary Number Permission ErrorValue Input Result Local Const Zero
		Unary Binary Select Record Access Reslice With Box HasType
		Unbox UnboxOr Var Counter Deref ApplyBuiltin
		Abstract Holding Payload SameType Satisfies Visited
		BuiltBy Component Construct Match FrozenField HeldMutex
		MayWait MayWaitAny SharedMutex AfterTasks`) {
		required = append(required, "/internal/ir.("+node+").valueNode")
	}
	declared := regexp.MustCompile(`^(/[^.]*)?\.(\([^)]*\)\.)?[^.]+$`)
	for _, command := range []string{"generate", "check"} {
		if command == "check" {
			needsAntt(t)
		}
		args := []string{command, "--verbose"}
		args = append(args, "--safety", filepath.Join(root, "..."))
		log := projectOutput(t, unsupported, args...)
		summary := fmt.Sprintf("Summary: packages=%d package-errors=0 declarations=%d selected=%d unspecified=0", packages, declarations, declarations)
		containsAll(t, log, summary)
		status := "GENERATED"
		if command == "check" {
			status = "VERIFIED"
		}
		seen := map[string]bool{}
		for _, line := range strings.Split(log, "\n") {
			if command == "generate" && strings.HasPrefix(line, status+" ") {
				_, label, ok := strings.Cut(line, " (")
				if !ok {
					t.Fatalf("missing function label in %q", line)
				}
				line = status + " " + strings.TrimSuffix(label, ")")
			}
			if name, ok := strings.CutPrefix(line, status+" github.com/peterzeller/go-verify"); ok {
				key, _, _ := strings.Cut(name, " ")
				seen[key] = true
			}
			if strings.HasPrefix(line, "Summary:") || strings.HasPrefix(line, "UNPROVED ") {
				t.Log(command, line)
			}
		}
		for _, key := range required {
			if !seen[key] {
				t.Errorf("lost %s %s", status, key)
			}
		}
		// The number of a literal shifts with an edit before it, so count them.
		literals := 0
		for key := range seen {
			if !declared.MatchString(key) {
				literals++
				delete(seen, key)
			}
		}
		if literals < 51 {
			t.Errorf("%s: only %d function literals", status, literals)
		}
		if command == "check" && len(seen) > len(required) {
			t.Errorf("promote new production proofs to the baseline: %v", seen)
		}
	}
}
