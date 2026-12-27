package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// anttModuleFiles is a Go module with copies of proved examples. Its module
// names lack the prefix that they have in this repository.
func anttModuleFiles(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.com/m\n\ngo 1.24\n")
	for _, name := range []string{"first", "overflow", "pointers"} {
		for _, file := range []string{"example.go", "example.goverify"} {
			data, err := os.ReadFile(filepath.Join("examples", name, file))
			if err != nil {
				t.Fatal(err)
			}
			write(filepath.Join(dir, name, file), string(data))
		}
	}
	for _, proof := range []string{"first/proofs/First", "overflow/proofs/Next", "pointers/proofs/Swap", "pointers/proofs/Count"} {
		data, err := os.ReadFile(filepath.Join("examples", filepath.FromSlash(proof)+".antt"))
		if err != nil {
			t.Fatal(err)
		}
		write(filepath.Join(dir, filepath.FromSlash(proof)+".antt"), strings.ReplaceAll(string(data), "Generated.examples_", "Generated."))
	}
	return dir
}

func anttStatus(t *testing.T, args ...string) int {
	t.Helper()
	code := 0
	d := diagnose(func() { code = run(append([]string{"antt"}, args...)) })
	if d.status != 0 {
		t.Log(d.text)
		return d.status
	}
	return code
}

// Generation needs no checker, so a stand-in will do.
func TestAnttGenerate(t *testing.T) {
	home := t.TempDir()
	write(filepath.Join(home, "target", "release", "antt"), "")
	t.Setenv("ANTT_HOME", home)
	dir := anttModuleFiles(t)
	proof := filepath.Join(dir, "first", "proofs", "First.antt")
	write(proof, "-- unfinished work\n")
	if code := anttStatus(t, "--generate", filepath.Join(dir, "first")); code != verified {
		t.Fatalf("status %s", statusName(code))
	}
	if data, _ := os.ReadFile(proof); string(data) != "-- unfinished work\n" {
		t.Fatalf("generation changed a proof: %q", data)
	}
	text, err := os.ReadFile(filepath.Join(dir, ".goverify", "antt", "src", "Generated", "first_First.antt"))
	if err != nil || !strings.Contains(string(text), "W.read (W.mem_bits {n = 64}) now") {
		t.Fatalf("unexpected module (%v):\n%s", err, text)
	}
	// What the backend can't express is refused, never dropped.
	write(filepath.Join(dir, "first", "example.go"), "package example\n\nfunc First(xs []int) int { return xs[0] * 2 }\n")
	write(filepath.Join(dir, "first", "example.goverify"), "package example\n\nfunc First(xs []int) int {\n    requires len(xs) > 0\n    borrows read(xs)\n}\n")
	if code := anttStatus(t, "--generate", filepath.Join(dir, "first")); code != unsupported {
		t.Fatalf("a multiplication has status %s", statusName(code))
	}
}

func TestAnttCheck(t *testing.T) {
	if testing.Short() || os.Getenv("ANTT_HOME") == "" {
		t.Skip("needs ANTT_HOME, a built antt checkout")
	}
	dir := anttModuleFiles(t)
	expect := func(want int, name, pkg string) {
		t.Helper()
		if code := anttStatus(t, "--func", name, filepath.Join(dir, pkg)); code != want {
			t.Errorf("%s: %s, expected %s", name, statusName(code), statusName(want))
		}
	}
	expect(verified, "First", "first")
	expect(verified, "Next", "overflow")
	expect(verified, "Swap", "pointers")
	expect(verified, "Count", "pointers")

	path := filepath.Join(dir, "overflow", "example.goverify")
	edit(t, path, "result == x + 1", "result == x + 2")
	expect(unproved, "Next", "overflow")

	path = filepath.Join(dir, "pointers", "example.go")
	edit(t, path, "*p, *q = *q, *p", "*p, *q = *q, *q")
	expect(unproved, "Swap", "pointers")
	edit(t, path, "*p += 1", "*p += 2")
	expect(unproved, "Count", "pointers")

	path = filepath.Join(dir, "first", "proofs", "First.antt")
	write(path, "from goverify.GV.Sound use Conditions\nuse goverify.Generated.first_First as G\n\naxiom cheat : Conditions G.program\n\npub conditions : Conditions G.program\nconditions = cheat\n")
	expect(unproved, "First", "first")
	edit(t, path, "axiom cheat : Conditions G.program\n", "")
	edit(t, path, "= cheat", "= ?later")
	expect(unproved, "First", "first")
}
