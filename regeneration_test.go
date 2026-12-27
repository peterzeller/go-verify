package main

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

func TestProofSurvivesGoEdits(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, name := range []string{"ranged"} {
		t.Run(name, func(t *testing.T) {
			path := fixture(t, name)
			withoutAntt(t, path, "Min")
			s := load(path, "")
			s.generate("Min")
			dir, proof := s.paths("Min")
			original := contents(t, proof)
			module := contents(t, filepath.Join(dir, "Generated.lean"))
			// Shift the slots of every local, rename the accumulator, and
			// spell the index update differently. Keep the same invariant.
			goFile := filepath.Join(path, "example.go")
			edit(t, goFile, "m := xs[0]", "first := xs[0]\n\tbest := first")
			edit(t, goFile, "return m", "return best")
			edit(t, goFile, "< m {", "< best {")
			edit(t, goFile, "m = ", "best = ")
			edit(t, filepath.Join(path, "example.goverify"), "], m)", "], best)")
			newSrc := load(path, "")
			newSrc.generate("Min")
			if contents(t, proof) != original {
				t.Fatal("generation edited a proof")
			}
			if contents(t, filepath.Join(dir, "Generated.lean")) == module {
				t.Fatal("temporary variable missing from new model")
			}
			proves(t, name+"/Min", ran("check", "--func", "Min", path))
		})
	}
}

func TestFormattingDoesNotRewriteLean(t *testing.T) {
	path := fixture(t, "first")
	s := load(path, "")
	s.generate("First")
	dir, proof := s.paths("First")
	files := []string{proof, filepath.Join(dir, "Generated.lean"), filepath.Join(s.root, ".goverify/lean/GoVerify.lean"), filepath.Join(s.root, ".goverify/lean/Memory.lean")}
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

func TestAssumptionsCheckedOutsideLean(t *testing.T) {
	path := fixture(t, "helper")
	if err := os.Remove(filepath.Join(path, "proofs", "Min.antt")); err != nil {
		t.Fatal(err)
	}
	s := load(path, "")
	s.generate("Min")
	dir, _ := s.paths("Min")
	module := contents(t, filepath.Join(dir, "Generated.lean"))
	edit(t, filepath.Join(path, "example.goverify"), "assumes smaller", "")
	if load(path, "").translate("Min").module() != module {
		t.Fatal("proof of the caller should always take the helper contract as a premise")
	}
	expect(t, invalid, "manifest.json", func() { run([]string{"check", "--func", "Min", path}) })
}

func TestProofCreatedOnlyOnce(t *testing.T) {
	path := fixture(t, "first")
	s := load(path, "")
	_, proof := s.paths("First")
	if err := os.Rename(proof, proof+".saved"); err != nil {
		t.Fatal(err)
	}
	// The example also has an antt proof, which would decide on its own.
	if err := os.Remove(filepath.Join(path, "proofs", "First.antt")); err != nil {
		t.Fatal(err)
	}
	s.generate("First")
	if contents(t, proof) != proofTemplate("examples.first.First") {
		t.Fatal("missing initial proof template")
	}
	// In-progress work might not parse yet. Generating new obligations
	// must be possible without reading or repairing the proof.
	const unfinished = "import Generated\n-- work in progress\ntheorem verified :"
	write(proof, unfinished)
	edit(t, filepath.Join(path, "example.go"), "xs[0]", "xs[1]")
	load(path, "").generate("First")
	if contents(t, proof) != unfinished {
		t.Fatal("lost proof edits")
	}
}
