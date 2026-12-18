package main

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func TestLeanToolchainKey(t *testing.T) {
	root := t.TempDir()
	exe := "lean"
	if runtime.GOOS == "windows" {
		exe += ".exe"
	}
	compiler := filepath.Join(root, "bin", exe)
	imported := filepath.Join(root, "lib", "lean", "Std", "Nested.olean")
	write(compiler, "compiler")
	write(imported, "before")
	key := func() digest {
		t.Helper()
		d, err := leanToolchainKey(root, compiler)
		if err != nil {
			t.Fatal(err)
		}
		return d
	}
	stamp := time.Unix(12345, 0)
	resetTime := func() {
		if err := os.Chtimes(imported, stamp, stamp); err != nil {
			t.Fatal(err)
		}
	}
	resetTime()
	original := key()
	write(imported, "edited")
	resetTime()
	if key() == original {
		t.Fatal("ignored changed import with identical size and timestamp")
	}
	write(imported, "before")
	if key() != original {
		t.Fatal("unchanged inputs depend on timestamps")
	}
	write(compiler, "different")
	if key() == original {
		t.Fatal("ignored changed compiler")
	}
}

func TestLeanCacheIntegrity(t *testing.T) {
	path := filepath.Join(t.TempDir(), "entry")
	input := moduleKey(digest{}, "Generated", "program")
	data := []byte("compiled")
	key := outputKey(input, data)
	if err := storeModule(path, key, data); err != nil {
		t.Fatal(err)
	}
	if got, hash := loadModule(path, input); string(got) != string(data) || hash != key {
		t.Fatal("lost cache entry")
	}
	for _, other := range []digest{
		moduleKey(digest{1}, "Generated", "program"),
		moduleKey(digest{}, "Proof", "program"),
		moduleKey(digest{}, "Generated", "another program"),
	} {
		if got, _ := loadModule(path, other); got != nil {
			t.Fatal("accepted object for different inputs")
		}
	}
	for _, damaged := range []string{"", "truncated", string(key[:]) + "modified"} {
		write(path, damaged)
		if got, _ := loadModule(path, input); got != nil {
			t.Fatal("accepted corrupt object")
		}
	}
}

func TestIncrementalCheck(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	path := incrementFixture(t)
	src := load(path, "")
	src.generate("Increment")
	args := []string{"check", "--func", "Increment", path}
	check := func(status int, counts string) {
		t.Helper()
		log := projectOutput(t, status, args...)
		containsAll(t, log, "Lean cache: "+counts)
	}
	check(conditional, "0 modules reused, 4 compiled")
	check(conditional, "4 modules reused, 0 compiled")

	// The contract seen by the caller is unchanged. Link the newly verified
	// implementation on this run even though the caller is a cache hit.
	edit(t, filepath.Join(path, "example.go"), "return x }", "return x + 1 }")
	load(path, "").generate("next")
	check(verified, "4 modules reused, 3 compiled")
	t.Run("audit edit", func(t *testing.T) {
		before := audit
		t.Cleanup(func() { audit = before })
		audit += "\n-- new audit source\n"
		log := projectOutput(t, verified, args...)
		containsAll(t, log, "Lean cache: 5 modules reused, 2 compiled")
	})
	_, proof := src.paths("next")
	original := contents(t, proof)
	write(proof, original+"\n-- proof edit\n")
	check(verified, "5 modules reused, 2 compiled")

	// Elaborating a sorry succeeds. Its independent audit must still fail
	// on every attempt, including when Proof.olean itself was reused.
	edit(t, proof, "go_auto program", "sorry")
	check(conditional, "5 modules reused, 2 compiled")
	check(conditional, "6 modules reused, 1 compiled")
	write(proof, original)
	check(verified, "7 modules reused, 0 compiled")

	// Staleness and dependency policy are checked before accepting a result.
	edit(t, filepath.Join(path, "example.goverify"), "assumes next", "")
	expect(t, invalid, "manifest.json", func() { run(args) })
	load(path, "").generate("Increment")
	check(verified, "7 modules reused, 0 compiled")
	write(proof, "import Generated\nopen GV\ntheorem verified : TotalCorrect program := by sorry\n")
	expect(t, unproved, "sorryAx", func() { run(args) })
	// Automatic search uses the template even when a different saved proof
	// has a compiled object in the same cache.
	log := projectOutput(t, verified, "prove", "--func", "Increment", path)
	containsAll(t, log, "Lean cache: 7 modules reused, 0 compiled")
	expect(t, unproved, "sorryAx", func() { run(args) })
	write(proof, original)

	// A semantically equivalent body change affects the generated program
	// and both descendants. The caller still imports the same contract.
	edit(t, filepath.Join(path, "example.go"), "return x + 1 }", "z := x + 1; return z }")
	expect(t, unproved, "stale", func() { run(args) })
	load(path, "").generate("next")
	check(verified, "4 modules reused, 3 compiled")

	log = projectOutput(t, verified, "check", "--no-cache", "--func", "Increment", path)
	if strings.Contains(log, "Lean cache:") {
		t.Fatal("--no-cache used the disk cache")
	}
}
