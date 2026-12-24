package lean

import (
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

func TestCheckNames(t *testing.T) {
	rejected := func(src string) (yes bool) {
		defer func() { yes = recover() != nil }()
		checkNames(src)
		return false
	}
	for _, src := range []string{
		"fun world «$s» => word «unlisted» -- unlisted\n",
		`argNames := ["unlisted", "a\"unlisted"]`,
		"world.unlisted + helper12 + body3",
	} {
		if rejected(src) {
			t.Errorf("rejected %s", src)
		}
	}
	for _, src := range []string{"unlisted", "(unlisted.at 0)", "world + unlisted"} {
		if !rejected(src) {
			t.Errorf("accepted %s", src)
		}
	}
}

// Every name that the printer passes to app or atom is listed, also if no
// example uses it.
func TestPrintedNames(t *testing.T) {
	quoted, name := regexp.MustCompile(`«[^»]*»|%\w`), regexp.MustCompile(`(^|[^\w.'])([A-Za-z_][\w']*)`)
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	found := 0
	for _, file := range files {
		if strings.HasSuffix(file, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(token.NewFileSet(), file, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		ast.Inspect(f, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok || len(call.Args) == 0 {
				return true
			}
			fn, ok := call.Fun.(*ast.Ident)
			lit, isLit := call.Args[0].(*ast.BasicLit)
			if !ok || !isLit || fn.Name != "app" && fn.Name != "atom" {
				return true
			}
			text, err := strconv.Unquote(lit.Value)
			if err != nil {
				t.Fatal(err)
			}
			for _, m := range name.FindAllStringSubmatch(quoted.ReplaceAllString(text, "0"), -1) {
				found++
				if m[2] != "_" && !isReserved(m[2]) && !unscoped[m[2]] {
					t.Errorf("%s: %s in %q is not listed", file, m[2], text)
				}
			}
			return true
		})
	}
	if found < 50 {
		t.Fatalf("found only %d names", found)
	}
}
