package main

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

// Editors keep their checked state if no file changes.
func TestFormattingDoesNotRewrite(t *testing.T) {
	path := fixture(t, "first")
	s := load(path, "")
	s.generate("First")
	dir, proof := s.paths("First")
	p := editorProject(s.root)
	files := []string{proof, filepath.Join(dir, "manifest.json"), p.path("Generated", "examples_first_First"), p.path("Audit", "examples_first_First"), p.path("GV", "World")}
	stamp := time.Unix(1000000000, 0)
	for _, file := range files {
		if err := os.Chtimes(file, stamp, stamp); err != nil {
			t.Fatal(err)
		}
	}
	edit(t, filepath.Join(path, "example.go"), "return xs[0]", "// Extract the first value.\n\nreturn (xs[0])")
	edit(t, filepath.Join(path, "example.goverify"), "requires", "\n    requires")
	load(path, "").generate("First")
	for _, file := range files {
		info, err := os.Stat(file)
		if err != nil {
			t.Fatal(err)
		}
		if !info.ModTime().Equal(stamp) {
			t.Errorf("unnecessary rewrite of %s", file)
		}
	}
}

// The caller's theorem always takes the helper's contract as a premise. An
// assumption only changes what the check asks of the helper.
func TestAssumptionsCheckedOutsideProof(t *testing.T) {
	path := fixture(t, "helper")
	module := load(path, "").translate("Min").module()
	edit(t, filepath.Join(path, "example.goverify"), "assumes smaller", "")
	if load(path, "").translate("Min").module() != module {
		t.Fatal("the assumption changed the program")
	}
}

func TestProofCreatedOnlyOnce(t *testing.T) {
	path := fixture(t, "first")
	s := load(path, "")
	_, proof := s.paths("First")
	if err := os.Remove(proof); err != nil {
		t.Fatal(err)
	}
	s.generate("First")
	if contents(t, proof) != s.translate("First").anttTemplate() {
		t.Fatal("missing initial proof")
	}
	// In-progress work might not parse yet. Generating new obligations
	// must be possible without reading or repairing the proof.
	const unfinished = "-- work in progress\npub conditions :"
	write(proof, unfinished)
	edit(t, filepath.Join(path, "example.go"), "xs[0]", "xs[1]")
	load(path, "").generate("First")
	if contents(t, proof) != unfinished {
		t.Fatal("lost proof edits")
	}
}

// A check prints the program again and ignores the module that the editor
// shows. So an edit of that module, or an outdated one, proves nothing about
// the function.
func TestEditedGeneratedModule(t *testing.T) {
	needsAntt(t)
	path := fixture(t, "first")
	src := load(path, "")
	src.generate("First")
	files, err := filepath.Glob(filepath.Join(path, "..", "..", ".goverify", "antt", "src", "Generated", "*First.antt"))
	if err != nil || len(files) != 1 {
		t.Fatal(files, err)
	}
	old := contents(t, files[0])
	check := []string{"check", "--func", "First", path}
	projectOutput(t, verified, check...)
	edit(t, filepath.Join(path, "example.go"), "xs[0]", "xs[1]")
	load(path, "").generate("First")
	if contents(t, files[0]) == old {
		t.Fatal("the generated module misses the edit")
	}
	write(files[0], old)
	expect(t, unproved, "", func() { run(check) })
}
