package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The whole module has one project for work on proofs. It holds the programs
// that a check prints and links to the saved proofs.
func TestEditorProject(t *testing.T) {
	root := projectFixture(t)
	sub := filepath.Join(root, "internal/lib")
	projectOutput(t, verified, "generate", "--func", "Same", sub)
	projectOutput(t, verified, "generate", filepath.Join(root, "..."))
	if _, err := os.Stat(filepath.Join(sub, ".goverify", "antt")); !os.IsNotExist(err) {
		t.Fatal("a package got a project of its own")
	}
	p := editorProject(root)
	for dir, key := range map[string]string{root: "Same", sub: "internal_lib_Same"} {
		src := load(dir, "")
		if contents(t, p.path("Generated", key)) != src.translate("Same").anttModules()[key] {
			t.Fatal("the project and a check have different programs for", key)
		}
		proof := filepath.Join(dir, "proofs", "Same.antt")
		write(proof, "-- edited\n"+contents(t, proof))
		if contents(t, p.path("Proof", key)) != contents(t, proof) {
			t.Fatal("the project has a copy of the proof", key)
		}
	}
	for _, kind := range []string{"Generated", "Proof", "Audit"} {
		containsAll(t, contents(t, filepath.Join(p.dir, "src", kind+".antt")), "pub mod Same\n", "pub mod internal_lib_Same\n")
	}
	for _, file := range []string{"antt/src/GV/World.antt", "antt/src/GV/Sound.antt"} {
		library, err := anttLibrary.ReadFile(file)
		if err != nil || contents(t, filepath.Join(p.dir, strings.TrimPrefix(file, "antt/"))) != string(library) {
			t.Fatal("different library", file, err)
		}
	}
}

func TestModuleNames(t *testing.T) {
	root := t.TempDir()
	seen := map[string]bool{}
	for _, tc := range [][2]string{
		{"a.b", "X"}, {"a/b", "X"}, {"a_b", "X"}, {"a_2eb", "X"}, {"a/2eb", "X"}, {"a", "b.X"}, {"a", "b_2eX"},
		{"1-x", "X"}, {"1-x", "Δ"}, {"aã", "X"}, {"a/c3/a3", "X"}, {"a", "c3.a3.X"},
	} {
		key := anttKey(moduleKey(root, filepath.Join(root, tc[0]), tc[1]))
		if seen[key] || strings.ContainsAny(key, "-./Δã") {
			t.Fatalf("ambiguous or invalid module %s for %v", key, tc)
		}
		seen[key] = true
	}
}

func TestProjectChecks(t *testing.T) {
	needsAntt(t)
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	root := copyProject(t, "project", true)
	pattern := filepath.Join(root, "...")
	projectOutput(t, verified, "generate", pattern)

	// An editor opens the generated project itself.
	p := editorProject(root)
	for _, key := range []string{"Same", "internal_lib_Same"} {
		cmd := exec.Command(anttTool(anttHome()), "check", filepath.Join("src", "Audit", key+".antt"))
		cmd.Dir = p.dir
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
	}
	// A check takes nothing from it.
	write(filepath.Join(p.dir, "antt-project.json"), "broken")
	write(p.path("Generated", "Same"), "broken")
	write(p.path("GV", "Sound"), "broken")
	for range 2 { // with an empty and with a filled cache
		containsAll(t, projectOutput(t, verified, "check", pattern), "verified=2")
	}

	// The cache knows proofs by their text, not by the name of the function.
	proof := filepath.Join(root, "proofs", "Same.antt")
	original := contents(t, proof)
	broken := strings.Replace(original, "nothing; ensures", "tt; ensures", 1)
	other := copyProject(t, "project", true)
	write(filepath.Join(other, "proofs", "Same.antt"), broken)
	expect(t, unproved, "Same.antt:", func() { run([]string{"check", "--func", "Same", other}) })
	projectOutput(t, verified, "check", "--func", "Same", root)

	// A broken proof is reported with its file, and the others still count.
	write(proof, broken)
	log := projectOutput(t, unproved, "check", "--verbose", pattern)
	containsAll(t, log, proof+":", "verified=1 unproved=1", "VERIFIED example.org/project/internal/lib.Same")
	lib := filepath.Join(root, "internal/lib/proofs/Same.antt")
	write(lib, "missingHelper")
	containsAll(t, projectOutput(t, unproved, "check", pattern), "verified=0 unproved=2", proof+":", lib+":")

	// The proof is about the contract as it is now, whether generated or not.
	write(proof, original)
	edit(t, filepath.Join(root, "main.goverify"), "result == x", "result != x")
	expect(t, unproved, proof+":", func() { run([]string{"check", "--func", "Same", root}) })
}
