package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The checked-in projects can be opened directly. Only edit private copies,
// and never import a developer's generated modules or local build products.
// Generation tests can start with just the sources and contracts.
func copyProject(t *testing.T, name string, includeProofs bool) string {
	t.Helper()
	root := t.TempDir()
	src := os.DirFS(filepath.Join("testdata", "remaining", name))
	err := fs.WalkDir(src, ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".goverify" || d.Name() == ".lake" || (!includeProofs && d.Name() == "proofs") {
				return fs.SkipDir
			}
			return nil
		}
		data, err := fs.ReadFile(src, path)
		if err == nil {
			write(filepath.Join(root, path), string(data))
		}
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	return root
}

// A bad declaration must invalidate a previously successful check.
func brokenDeclaration(name string) string {
	return "\nbroken : Unit\nbroken = " + name + "\n"
}

func TestAnttRemaining(t *testing.T) {
	needsAntt(t)
	t.Run("RecursionProofs", anttRecursionProofs)
	t.Run("OwnedUnfinished", ownedUnfinished)
	t.Run("AssertUnfinished", assertUnfinished)
	t.Run("NamedProofIsolation", namedProofIsolation)
	t.Run("LinkedProofs", linkedProofs)
	t.Run("ProofSummaryOutput", proofSummaryOutput)
	t.Run("MissingHelper", missingHelper)
	t.Run("RepositoryEditorProject", func(t *testing.T) {
		root := copyProject(t, "project", true)
		projectOutput(t, verified, "generate", filepath.Join(root, "..."))
		// Run both audits in the generated editor project.
		p := editorProject(root)
		p.tool = anttTool(anttHome())
		for _, name := range []string{"Same", "internal_lib_Same"} {
			if ok, log := p.run(p.path("Audit", name)); !ok {
				t.Fatal(log)
			}
		}
		edit(t, filepath.Join(root, "internal/lib/lib.go"), "return x", "return x+1")
		projectOutput(t, verified, "generate", filepath.Join(root, "..."))
		if ok, log := p.run(p.path("Audit", "internal_lib_Same")); ok || !strings.Contains(log, "internal_lib_Same") {
			t.Fatal("stale editor proof", log)
		}
	})
	t.Run("HexDifferential", anttHexDifferential)
	t.Run("SharedDefinitions", sharedDefinitions)
}

// Sum, Count and CountBoth import Recursion. Triangle is independent.
func anttRecursionProofs(t *testing.T) {
	dir := anttFixture(t, "recursion")
	path := filepath.Join(moduleRoot(dir), "proofs/Lemmas/Recursion.antt")
	original := contents(t, path)
	projectOutput(t, verified, "generate", dir)
	if contents(t, path) != original {
		t.Fatal("generate changed the shared lemma")
	}
	check := func(status int, summary string) {
		t.Helper()
		containsAll(t, projectOutput(t, status, "check", dir), summary)
	}
	check(verified, "verified=4")
	write(path, "use goverify.Lemmas.Missing as M\n"+original)
	check(unproved, "verified=1 unproved=3")
	write(filepath.Join(filepath.Dir(path), "Missing.antt"), "use goverify.Lemmas.Recursion as R\n")
	check(unproved, "verified=1 unproved=3")
	write(path, original)
	edit(t, path, "sum_last [] x = bits_ext (ap (λ n. n % (2 ^ 64)) omega)", "sum_last [] x = ?unfinished")
	check(unproved, "verified=1 unproved=3")
	write(path, original)
	check(verified, "verified=4")
	spec := filepath.Join(dir, "recursion.goverify")
	edit(t, spec, "return s[0] + sum(s[1:])", "return sum(s[1:]) - s[0]")
	edit(t, spec, "ensures integer(result) == upTo(integer(n))", "ensures integer(result) == upTo(integer(n)) + 1")
	projectOutput(t, verified, "generate", dir)
	check(unproved, "unproved=4")
}

// Check each standalone project theorem in isolation so a bad helper
// cannot mask a bad caller. The linked workspaces exercise both ends of
// each call in linkedProofs and sharedDefinitions.
func rejectProjectProofs(t *testing.T) {
	for _, tc := range []struct{ project, pkg, name, file, from, to string }{
		{"project", "", "Same", "main.go", "return x", "return x + 1"},
		{"project", "internal/lib", "Same", "lib.go", "return x", "return x + 1"},
		{"increment", "", "Increment", "example.go", "return y", "return y + 1"},
		{"owned", "", "Next", "a.go", "return p.next", "return p"},
		{"named", "", "Id", "id.goverify", "int {}", "int { ensures false }"},
		{"named", "", "Id@safety", "id.goverify", "spec safety {}", "spec safety { ensures false }"},
		{"named", "", "Id@functional", "id.go", "return x", "return x + 1"},
		{"named", "", "Default", "id.goverify", "func Default(x int) int {}", "func Default(x int) int { ensures false }"},
		{"named", "", "Use@safety", "id.goverify", "uses Id.safety }", "uses Id.safety ensures false }"},
		{"named", "", "Use@functional", "id.go", "return Id(x)", "return Id(x) + 1"},
	} {
		t.Run(filepath.Join(tc.project, tc.pkg, tc.name), func(t *testing.T) {
			dir := filepath.Join(copyProject(t, tc.project, true), tc.pkg)
			edit(t, filepath.Join(dir, tc.file), tc.from, tc.to)
			if d := anttAlone(t, dir, tc.name); d.status != unproved || !strings.Contains(d.text, tc.name+".antt:") {
				t.Fatalf("expected a rejected proof, got %s: %s", statusName(d.status), d.text)
			}
		})
	}
}
