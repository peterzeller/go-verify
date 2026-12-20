package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Capture a command without constraining Lean diagnostics to a pipe buffer.
func projectOutput(t *testing.T, want int, args ...string) string {
	t.Helper()
	out, err := os.CreateTemp(t.TempDir(), "output")
	if err != nil {
		t.Fatal(err)
	}
	saved := os.Stdout
	os.Stdout = out
	defer func() { os.Stdout = saved; out.Close() }()
	var got int
	d := diagnose(func() { got = run(args) })
	log := contents(t, out.Name())
	if d.status != 0 || got != want {
		t.Fatalf("%v: want %d, got %d (diagnostic %+v)\n%s", args, want, got, d, log)
	}
	return log
}

func containsAll(t *testing.T, log string, fragments ...string) {
	t.Helper()
	for _, fragment := range fragments {
		if !strings.Contains(log, fragment) {
			t.Fatalf("missing %q in:\n%s", fragment, log)
		}
	}
}

func projectFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/project\n\ngo 1.24.4\n")
	write(filepath.Join(root, "internal/lib/lib.go"), `package lib
type N = int
func Same(x int) int { return x }`)
	write(filepath.Join(root, "internal/lib/lib.goverify"), `package lib
func Same(x int) int { ensures result == x }`)
	write(filepath.Join(root, "main.go"), `package project
import "example.org/project/internal/lib"
func Same(x lib.N) int { return x }
type T struct{}
func (*T) Same() {}
func Other(x int) int { return x }
func init() {}`)
	write(filepath.Join(root, "main.goverify"), `package project
func Same(x int) int { ensures result == x }`)
	write(filepath.Join(root, "main_test.go"), "package project\nfunc OnlyInTests() {}")
	write(filepath.Join(root, "inactive.go"), "//go:build ignore\n\npackage project\nfunc Inactive() {}")
	write(filepath.Join(root, "nested/go.mod"), "module example.org/nested\n")
	write(filepath.Join(root, "nested/n.go"), "package nested\nfunc Separate() {}")
	return root
}

func TestProjectDiscovery(t *testing.T) {
	root := projectFixture(t)
	pattern := filepath.Join(root, "...")
	log := projectOutput(t, verified, "generate", pattern)
	containsAll(t, log, "GENERATED example.org/project.Same", "GENERATED example.org/project/internal/lib.Same",
		"UNSPECIFIED example.org/project.(*T).Same", "UNSPECIFIED example.org/project.init@main.go:7",
		"packages=2 package-errors=0 declarations=5 selected=2 unspecified=3 generated=2")
	if strings.Contains(log, "VERIFIED") {
		t.Fatal("generation reported a proof")
	}
	proof := filepath.Join(root, "internal/lib/proofs/Same.lean")
	write(proof, "unfinished")
	log = projectOutput(t, unsupported, "generate", "--safety", pattern)
	containsAll(t, log, "GENERATED example.org/project.(*T).Same", "GENERATED example.org/project.Other [implicit safety]",
		"declarations=5 selected=5 unspecified=0 generated=4 unsupported=1")
	if contents(t, proof) != "unfinished" {
		t.Fatal("overwrote a proof")
	}
	containsAll(t, contents(t, filepath.Join(root, ".goverify/Other/manifest.json")), `"ImplicitSafety": true`)
	if _, err := os.Stat(filepath.Join(root, "proofs", "init.lean")); !os.IsNotExist(err) {
		t.Fatal("generated a proof for init")
	}
	log = projectOutput(t, verified, "generate", root)
	containsAll(t, log, "packages=1", "selected=1 unspecified=3")
	expect(t, invalid, "single package", func() { run([]string{"prove", "--func", "Same", pattern}) })
	expect(t, invalid, "--func", func() { run([]string{"test", "--case", "{}", pattern}) })
	expect(t, invalid, "--func", func() { run([]string{"test", "--func=", pattern}) })
}

func TestProjectDiagnostics(t *testing.T) {
	root := projectFixture(t)
	pattern := filepath.Join(root, "...")
	alt := t.TempDir()
	write(filepath.Join(alt, "main.goverify"), "package project\nfunc Other(x int) int {}")
	log := projectOutput(t, invalid, "generate", "--safety", "--spec-dir", alt, pattern)
	containsAll(t, log, "missing contract file", filepath.Join(alt, "internal/lib/lib.goverify"))
	write(filepath.Join(alt, "internal/lib/lib.goverify"), "package lib\nfunc Same(x int) int {}")
	log = projectOutput(t, verified, "generate", "--spec-dir", alt, pattern)
	containsAll(t, log, "UNSPECIFIED example.org/project.Same", "GENERATED example.org/project.Other",
		"GENERATED example.org/project/internal/lib.Same", "selected=2")
	write(filepath.Join(root, "main.goverify"), "package project\nfunc Missing() {}")
	log = projectOutput(t, invalid, "generate", "--safety", pattern)
	containsAll(t, log, "no matching Go function Missing", "package-errors=1", "GENERATED example.org/project/internal/lib.Same")
	write(filepath.Join(root, "main.goverify"), "package project\nfunc Same(x bool) int {}")
	log = projectOutput(t, invalid, "generate", root)
	containsAll(t, log, "parameter 1 type or name mismatch")
	write(filepath.Join(root, "main.go"), "package project\nfunc Same() { bogus() }")
	log = projectOutput(t, invalid, "generate", pattern)
	containsAll(t, log, "undefined: bogus", "GENERATED example.org/project/internal/lib.Same")
}

func TestSafetyContracts(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "lib.go"), `package example
type Point struct{ X int }
func Move(p *Point) { if p != nil { p.X++ } }
func Count(m map[int]int, k int) { if m != nil { m[k]++ } }
func Shadow(xs []int) int { if true { xs := Point{}; xs.X++; return xs.X }; return len(xs) }
func Fill(xs []int) { for i := range xs { xs[i] = 1 } }
func Spin() { for {} }
func Unnamed(int) {}`)
	log := projectOutput(t, invalid, "generate", dir)
	containsAll(t, log, "no functions selected", "selected=0 unspecified=6")
	// The default specification has an empty footprint. Each write is
	// reported with the clause that grants it. Nothing is inferred.
	log = projectOutput(t, unsupported, "generate", "--safety", dir)
	containsAll(t, log, "generated=2 unproved=1 unsupported=3", "decreases",
		"Move [implicit safety]", "requires borrows write", "Fill [implicit safety]")
	if strings.Contains(log, "Borrows ") {
		t.Fatal("the default specification must not list borrows")
	}
	write(filepath.Join(dir, "lib.goverify"), `package example
func Move(p *Point) { borrows write(p) }
func Count(m map[int]int, k int) { borrows write(m) }`)
	log = projectOutput(t, unsupported, "generate", "--safety", dir)
	containsAll(t, log, "generated=4 unproved=1 unsupported=1", "Borrows write(p)", "Borrows write(m)")
	s := load(dir, "")
	s.safety = true
	if !s.translate("Move").program.Writable() || s.translate("Shadow").program.Writable() {
		t.Fatal("incorrect write permission")
	}
	write(filepath.Join(dir, "lib.goverify"), "package example\nfunc Move(p *Point) {}")
	expect(t, unsupported, "requires borrows write", func() { run([]string{"generate", "--safety", "--func", "Move", dir}) })
	write(filepath.Join(dir, "lib.goverify"), "package example\nfunc Move(")
	expect(t, invalid, "lib.goverify", func() { run([]string{"generate", "--safety", "--func", "Move", dir}) })
}

func TestProjectProperties(t *testing.T) {
	if testing.Short() {
		t.Skip("native and Lean test workers")
	}
	root := projectFixture(t)
	edit(t, filepath.Join(root, "main.goverify"), "result == x", "result != x")
	log := projectOutput(t, unproved, "test", "--differential", "--cases", "3", filepath.Join(root, "..."))
	containsAll(t, log, "COUNTEREXAMPLE example.org/project.Same", "TESTED example.org/project/internal/lib.Same",
		"Go–Lean comparison completed for 3 candidates (0 incomplete)", "selected=2 unspecified=3 tested=1 counterexample=1")
}

func TestSafetyHelperContracts(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "lib.go"), `package example
func Caller(x int) int { r := helper(x); return r }
func helper(x int) int { return x }`)
	spec := filepath.Join(dir, "lib.goverify")
	write(spec, "package example\nfunc Caller(x int) int { assumes helper }")
	expect(t, invalid, "requires an explicit helper contract", func() {
		run([]string{"generate", "--safety", "--func", "Caller", dir})
	})
	write(spec, "package example\nfunc Caller(x int) int {}")
	log := projectOutput(t, verified, "generate", "--safety", dir)
	containsAll(t, log, "helper [implicit safety]", "generated=2")
	// Even when the programs elaborate identically, the provenance changed.
	write(spec, contents(t, spec)+"\nfunc helper(x int) int {}")
	expect(t, invalid, "manifest.json", func() {
		run([]string{"check", "--safety", "--func", "helper", dir})
	})
}

func TestProjectSafetyProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	module := t.TempDir()
	root := filepath.Join(module, "internal/property/worker")
	write(filepath.Join(module, "go.mod"), "module example.org/safety\n\ngo 1.24.4\n")
	// Exercise the real worker without creating proofs in the source tree.
	for _, name := range []string{"check.go", "data.go", "run.go"} {
		write(filepath.Join(root, name), contents(t, filepath.Join("internal/property/worker", name)))
	}
	write(filepath.Join(root, "proofs/gvBool.lean"), contents(t, "internal/property/worker/proofs/gvBool.lean"))
	write(filepath.Join(root, "bad/bad.go"), `package bad
func gvBool(xs []int) int { return xs[0] }
func FirstOrZero(xs []int) int { if len(xs) == 0 { return 0 }; return xs[0] }
func Fill(xs []int) { for i := range xs { xs[i] = 1 } }
func Bad(x int) int { return x }
func First(xs []int) int { return xs[0] }`)
	write(filepath.Join(root, "bad/bad.goverify"), `package bad
func Bad(x int) int { ensures result != x }
func First(xs []int) int { requires len(xs) > 0 borrows read(xs) ensures result == xs[0] }
func FirstOrZero(xs []int) int { borrows read(xs) }`)
	log := projectOutput(t, unsupported, "prove", "--safety", filepath.Join(root, "..."))
	// Functions without a contract have an empty footprint. Reads and writes
	// of their inputs fail with the clause to add.
	containsAll(t, log, "VERIFIED example.org/safety/internal/property/worker.gvBool [implicit safety]", "UNPROVED example.org/safety/internal/property/worker/bad.gvBool [implicit safety]",
		"UNPROVED example.org/safety/internal/property/worker/bad.Bad", "VERIFIED example.org/safety/internal/property/worker/bad.First", "Requires len(xs) > 0",
		"VERIFIED example.org/safety/internal/property/worker/bad.FirstOrZero", "Borrows read(xs)",
		"UNSUPPORTED example.org/safety/internal/property/worker/bad.Fill [implicit safety]", "requires borrows write on the parameter",
		"missing borrows read(xs) for the read at", "go-verify check --safety --func gvBool",
		"UNPROVED example.org/safety/internal/property/worker.(*gvTrace).writable [implicit safety]", "missing borrows read(t.writes)",
		"verified=3 unproved=3 unsupported=", "Trusted:")
	log = projectOutput(t, unsupported, "check", "--safety", root)
	containsAll(t, log, "VERIFIED example.org/safety/internal/property/worker.gvBool [implicit safety]", "UNPROVED example.org/safety/internal/property/worker.(*gvTrace).writable [implicit safety]", "verified=1 unproved=1 unsupported=")
}
