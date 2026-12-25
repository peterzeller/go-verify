package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestEditorProject(t *testing.T) {
	root := projectFixture(t)
	sub := filepath.Join(root, "internal/lib")
	projectOutput(t, verified, "generate", "--func", "Same", sub)
	projectOutput(t, verified, "generate", root)
	for _, name := range []string{"lakefile.toml", "lean-toolchain"} {
		if _, err := os.Stat(filepath.Join(sub, name)); !os.IsNotExist(err) {
			t.Fatalf("unexpected nested %s", name)
		}
	}
	for dir, key := range map[string]string{root: "Same", sub: "internal.lib.Same"} {
		mod := "Generated." + key
		containsAll(t, contents(t, filepath.Join(dir, "proofs", "Same.lean")), "import "+mod+"\n")
		model := contents(t, modulePath(filepath.Join(root, ".goverify", "lean"), mod, ".lean"))
		if model != contents(t, filepath.Join(dir, ".goverify", "Same", "Generated.lean")) {
			t.Fatal("editor and CLI programs differ", key)
		}
		// Regeneration also migrates the old per-function library layout.
		for _, name := range []string{"GoVerify.lean", "Memory.lean"} {
			write(filepath.Join(dir, ".goverify", "Same", name), "old generated library")
		}
		projectOutput(t, verified, "generate", "--func", "Same", dir)
		files, err := os.ReadDir(filepath.Join(dir, ".goverify", "Same"))
		if err != nil || len(files) != 2 || files[0].Name() != "Generated.lean" || files[1].Name() != "manifest.json" {
			t.Fatalf("expected just a program and manifest: %v %v", files, err)
		}
	}
	for name, data := range map[string]string{"GoVerify.lean": library, "Memory.lean": memoryLibrary} {
		if contents(t, filepath.Join(root, ".goverify", "lean", name)) != data {
			t.Fatal("missing shared library", name)
		}
	}
	for _, name := range []string{"lakefile.toml", "lean-toolchain"} {
		write(filepath.Join(root, name), "user-owned")
	}
	projectOutput(t, verified, "generate", filepath.Join(root, "..."))
	for _, name := range []string{"lakefile.toml", "lean-toolchain"} {
		if contents(t, filepath.Join(root, name)) != "user-owned" {
			t.Fatalf("overwrote %s", name)
		}
	}
	other := projectFixture(t)
	write(filepath.Join(other, "lakefile.lean"), "import Lake")
	projectOutput(t, verified, "generate", other)
	if _, err := os.Stat(filepath.Join(other, "lakefile.toml")); !os.IsNotExist(err) {
		t.Fatal("shadowed a user Lake project")
	}
}

func TestRepositoryLakeProject(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := projectFixture(t)
	write(filepath.Join(root, "lakefile.toml"), contents(t, "lakefile.toml"))
	projectOutput(t, verified, "generate", filepath.Join(root, "..."))
	for _, file := range []string{"proofs/Same.lean", "internal/lib/proofs/Same.lean"} {
		cmd := exec.Command("lake", "setup-file", file)
		cmd.Dir = root
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("repository editor configuration: %v\n%s", err, out)
		}
	}
}

func TestLeanModuleNames(t *testing.T) {
	root := t.TempDir()
	seen := map[string]bool{}
	for _, tc := range [][2]string{{"a.b", "X"}, {"a/b", "X"}, {"a_2eb", "X"}, {"a", "b.X"}, {"a", "b_2eX"}, {"1-x", "X"}, {"1-x", "Δ"}} {
		key := moduleKey(root, filepath.Join(root, tc[0]), tc[1])
		if seen[key] || strings.ContainsAny(key, "-/Δ") {
			t.Fatalf("ambiguous or invalid Lean module %s", key)
		}
		seen[key] = true
	}
}

// A fresh checkout must be able to use the published core without building
// anything. In particular, relocation must preserve Lake's native traces.
func checkCoreReuse(t *testing.T, root string, native bool) {
	t.Helper()
	l, err := openLake(root, native)
	if err != nil {
		t.Fatal(err)
	}
	defer l.lock.Unlock()
	l.core.setup(l.dir)
	installCore(l.coreDir, l.dir, func(string) { t.Fatal("second checkout rebuilt the core") })
	for _, name := range []string{"Generated", "Proof", "Audit"} {
		if _, err := os.Stat(filepath.Join(l.dir, ".lake/build/lib/lean", name)); !os.IsNotExist(err) {
			t.Fatalf("unexpected %s in shared core", name)
		}
	}
	cmd := exec.Command("lake", "--rehash", "--no-build", "build", l.core.target)
	cmd.Dir = l.dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lake could not reuse the core: %v\n%s", err, out)
	}
}

func TestLakeProject(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := projectFixture(t)
	cache := t.TempDir()
	t.Setenv("GOVERIFY_CACHE", cache)
	pattern := filepath.Join(root, "...")
	projectOutput(t, verified, "generate", pattern)

	// The language server requests the imports for each open document from
	// the same workspace. Exercise the generated Lake configuration itself.
	for _, file := range []string{"proofs/Same.lean", "internal/lib/proofs/Same.lean"} {
		for _, args := range [][]string{{"setup-file", filepath.Join(root, file)}, {"lean", file}} {
			cmd := exec.Command("lake", args...)
			cmd.Dir = root
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("lake %v: %v\n%s", args, err, out)
			}
		}
	}

	// Checking must be independent of the editor's configuration and objects.
	write(filepath.Join(root, "lakefile.toml"), "invalid editor configuration")
	write(modulePath(filepath.Join(root, ".goverify/lean/.lake/build/lib/lean"), "Generated.Same", ".olean"), "invalid")
	containsAll(t, projectOutput(t, verified, "check", pattern), "verified=2")
	objects, err := filepath.Glob(filepath.Join(cache, "go-verify/lake-v1/*/.lake/build/lib/lean/Audit/Same.olean"))
	if err != nil || len(objects) != 1 {
		t.Fatalf("missing private audit: %v %v", objects, err)
	}
	stamp := time.Unix(1000000000, 0)
	if err := os.Chtimes(objects[0], stamp, stamp); err != nil {
		t.Fatal(err)
	}
	projectOutput(t, verified, "check", pattern)
	if info, err := os.Stat(objects[0]); err != nil || !info.ModTime().Equal(stamp) {
		t.Fatal("Lake rebuilt an unchanged audit")
	}

	t.Run("shared core and separate audits", func(t *testing.T) {
		other := projectFixture(t)
		checkCoreReuse(t, other, false)
		projectOutput(t, verified, "generate", "--func", "Same", other)
		edit(t, filepath.Join(other, "proofs/Same.lean"), "go_mem_auto program", "sorry")
		expect(t, unproved, "sorryAx", func() { run([]string{"check", "--func", "Same", other}) })
		projectOutput(t, verified, "check", "--func", "Same", root)
	})

	proof := filepath.Join(root, "proofs/Same.lean")
	original := contents(t, proof)
	edit(t, proof, "go_mem_auto program", "sorry")
	log := projectOutput(t, unproved, "check", "--verbose", pattern)
	containsAll(t, log, "sorryAx", proof+":", "verified=1 unproved=1", "VERIFIED example.org/project/internal/lib.Same")
	if strings.Contains(log, "./"+proof) {
		t.Fatal("broken absolute proof path in Lake diagnostic")
	}
	// Fail both targets after successful builds. A failed proof cannot be
	// reused by Lake, so any single-target retries repeat elaboration.
	other := filepath.Join(root, "internal/lib/proofs/Same.lean")
	otherOriginal := contents(t, other)
	write(proof, strings.Replace(original, "go_mem_auto program", "exact missingRoot", 1))
	write(other, strings.Replace(otherOriginal, "go_mem_auto program", "exact missingHelper", 1))
	t.Run("failed batch", func(t *testing.T) {
		audits := 0
		record := recordLeanTime
		defer func() { recordLeanTime = record }()
		recordLeanTime = func(stage string, start time.Time) {
			if stage == "Lake Audit" {
				audits++
			}
			record(stage, start)
		}
		log := projectOutput(t, unproved, "check", pattern)
		containsAll(t, log, "verified=0 unproved=2", proof+":", other+":", "missingRoot", "missingHelper")
		if audits != 1 {
			t.Fatalf("expected one audit batch, got %d Lake audit calls", audits)
		}
	})
	write(other, otherOriginal)
	write(proof, strings.Replace(original, "go_mem_auto program", "sorry", 1))
	projectOutput(t, verified, "prove", "--func", "Same", root)
	expect(t, unproved, "sorryAx", func() { run([]string{"check", "--func", "Same", root}) })
	write(proof, original)
	edit(t, filepath.Join(root, "main.goverify"), "result == x", "result != x")
	expect(t, invalid, "stale", func() { run([]string{"check", "--func", "Same", root}) })
	projectOutput(t, verified, "generate", root)
	expect(t, unproved, "ensures stays open", func() { run([]string{"check", "--func", "Same", root}) })

	// A focused check builds just the caller and its reachable helper.
	// Reuse this test's private core library, then invalidate one proof.
	values := filepath.Join(root, "examples", "values")
	for _, file := range []string{"example.go", "example.goverify", "proofs/Move.lean", "proofs/MoveTwice.lean"} {
		write(filepath.Join(values, file), contents(t, filepath.Join("examples", "values", file)))
	}
	for _, name := range []string{"Move", "MoveTwice"} {
		projectOutput(t, verified, "generate", "--func", name, values)
	}
	t.Run("goal budget", func(t *testing.T) {
		path := filepath.Join(values, "proofs/Move.lean")
		saved := contents(t, path)
		d := diagnose(func() { run([]string{"prove", "--goal-budget", "1", "--func", "Move", values}) })
		containsAll(t, d.text, "Goal budget exhausted", "stays open", "go-verify check")
		if d.status != unproved || strings.Count(d.text, "Goal budget exhausted") != 1 {
			t.Fatalf("expected only the first open condition: %+v", d)
		}
		projectOutput(t, verified, "prove", "--deep", "--func", "Move", values)
		if contents(t, path) != saved {
			t.Fatal("automatic search changed the saved proof")
		}
	})
	t.Run("strategy replay", func(t *testing.T) {
		proof := filepath.Join(values, "proofs/Move.lean")
		saved := contents(t, proof)
		defer write(proof, saved)
		projectOutput(t, verified, "prove", "--func", "Move", values)
		files, err := filepath.Glob(filepath.Join(cache, "go-verify/lake-v1/*/Proof/examples/values/Move.strategies"))
		if err != nil || len(files) != 1 {
			t.Fatalf("expected strategies for Move: %v (%v)", files, err)
		}
		hints := contents(t, files[0])
		containsAll(t, hints, "ensures1", "ensures2")
		// Invalidate just the first postcondition's choice. The second
		// must still replay, and the corrupt line must have no effect.
		write(files[0], hints+`["ensures1",{"route":"search","leaves":[999999]}]
invalid JSON
`)
		edit(t, proof, "theorem verified", "set_option trace.goverify.replay true\n\ntheorem verified")
		edited := contents(t, proof)
		projectOutput(t, verified, "check", "--func", "Move", values)
		traces, err := filepath.Glob(filepath.Join(cache, "go-verify/lake-v1/*/.lake/build/lib/lean/Proof/examples/values/Move.trace"))
		if err != nil || len(traces) != 1 {
			t.Fatalf("expected one Move trace: %v (%v)", traces, err)
		}
		containsAll(t, contents(t, traces[0]), "retrying ensures1", "replayed ensures2")
		if contents(t, proof) != edited || strings.Contains(contents(t, files[0]), "999999") {
			t.Fatal("expected refreshed strategies and an unchanged handwritten proof")
		}
	})
	s := load(values, "")
	l, err := openLake(s.root, false)
	if err != nil {
		t.Fatal(err)
	}
	func() {
		defer l.lock.Unlock()
		c := checker{src: s, lake: l}
		c.stageDependencies("MoveTwice")
		if len(l.pending) != 2 {
			t.Fatalf("expected two staged targets, got %d", len(l.pending))
		}
		for key, input := range l.pending {
			if !input.ready {
				t.Fatalf("batch did not audit %s", key)
			}
		}
	}()
	edit(t, filepath.Join(values, "proofs/Move.lean"), "go_mem_vcs program", "sorry")
	expect(t, unproved, "dependency Move", func() { run([]string{"check", "--func", "MoveTwice", values}) })
}

func TestNativeTacticsRequireCache(t *testing.T) {
	for _, cmd := range []string{"check", "prove"} {
		t.Setenv("GOVERIFY_CACHE", "off")
		expect(t, invalid, "--native-tactics requires", func() {
			run([]string{cmd, "--native-tactics", "."})
		})
		t.Setenv("GOVERIFY_CACHE", t.TempDir())
		expect(t, invalid, "--native-tactics requires", func() {
			run([]string{cmd, "--native-tactics", "--no-cache", "."})
		})
	}
}

func TestNativeTactics(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	cache := t.TempDir()
	t.Setenv("GOVERIFY_CACHE", cache)
	dir := fixture(t, "first")
	projectOutput(t, verified, "prove", "--native-tactics", "--func", "First", dir)
	projectOutput(t, verified, "check", "--native-tactics", dir)
	checkCoreReuse(t, t.TempDir(), true)

	// A successful proof alone would also pass with interpreted tactics.
	// Check which shared library Lake supplied to the proof elaborator.
	files, err := filepath.Glob(filepath.Join(cache, "go-verify/lake-native-v1/*/.lake/build/ir/Proof/examples/first/First.setup.json"))
	if err != nil || len(files) != 1 {
		t.Fatalf("expected one native proof setup, got %v (%v)", files, err)
	}
	containsAll(t, contents(t, files[0]), "GoVerifyCore")

	// A partial proof may close one goal before the audit rejects sorry.
	// Its partial strategies must never displace the audited file.
	hints, err := filepath.Glob(filepath.Join(cache, "go-verify/lake-native-v1/*/Proof/examples/first/First.strategies"))
	if err != nil || len(hints) != 1 {
		t.Fatalf("expected native strategies: %v (%v)", hints, err)
	}
	audited := contents(t, hints[0])
	containsAll(t, audited, "return.safe", "ensures")
	proof := filepath.Join(dir, "proofs", "First.lean")
	original := contents(t, proof)
	edit(t, proof, "all_goals go_mem_close", "case return.safe => go_mem_close\n  all_goals sorry")
	containsAll(t, projectOutput(t, unproved, "check", "--native-tactics", dir), "sorryAx")
	if contents(t, hints[0]) != audited {
		t.Fatal("failed audit replaced previous strategies")
	}
	write(proof, original)
	edit(t, filepath.Join(dir, "example.goverify"), "result == xs[0]", "result != xs[0]")
	containsAll(t, projectOutput(t, unproved, "prove", "--native-tactics", dir), "go-verify check --native-tactics", "stays open")
}

func TestBatchFailures(t *testing.T) {
	const log = `✖ [4/9] Building Proof.a.Same (1.2s)
trace: .> lean ...
error: ./Proof/a/Same.lean:5:2: ensures stays open:
  ⊢ False
error: Lean exited with code 1
⚠ [5/9] Built Proof.Same (1s)
warning: Proof/Same.lean:5:2: declaration uses 'sorry'
✖ [8/9] Building Audit.Same (1s)
error: Audit/Same.lean:7:2: disallowed proof dependency sorryAx
error: Lean exited with code 1
Some required targets logged failures:
- Audit.Same
- Proof.a.Same
error: build failed
`
	keys := []string{"Same", "a.Same", "Other"}
	for _, output := range []string{log, strings.ReplaceAll(log, "\n", "\r\n")} {
		got := batchFailures(output, keys)
		containsAll(t, got["a.Same"], "ensures stays open", "⊢ False")
		containsAll(t, got["Same"], "sorryAx")
		if len(got) != 2 || strings.Contains(got["Same"], "ensures") || strings.Contains(got["a.Same"], "sorry") {
			t.Fatalf("mixed diagnostics: %v", got)
		}
	}
	for _, tc := range [][2]string{
		{"error: build failed\n", ""},
		{"- Proof.a.Same", "- Proof.Other"},
		{"- Proof.a.Same", "- Generated.a.Same"},
		{"- Proof.a.Same", "- Proof.a.Same\n- Proof.a.Same"},
		{"Building Proof.a.Same", "Building Proof.Unknown"},
		{"./Proof/a/Same.lean", "Proof/Same.lean"},
		{"Lean exited with code 1", "Lean exited with code 137"},
		{"✖", "unknown"},
	} {
		if got := batchFailures(strings.Replace(log, tc[0], tc[1], 1), keys); len(got) != 0 {
			t.Errorf("ambiguous %q: %v", tc, got)
		}
	}
}
