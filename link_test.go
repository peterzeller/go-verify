package main

import (
	"os"
	"path/filepath"
	"testing"
)

// Use the same function name at both ends of a package boundary. A result
// cache keyed only by local function name would miss the broken callee.
func TestLinkedProofs(t *testing.T) {
	dir, work := t.TempDir(), t.TempDir()
	const pkg = "example.org/app/lib"
	write(filepath.Join(dir, "go.mod"), "module example.org/app\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "main.go"), `package app
import other "example.org/app/lib"
func Id(x int) int { return other.Id(x) }
`)
	lib := filepath.Join(dir, "lib", "lib.go")
	write(lib, "package lib\nfunc Id(x int) int { return x }\n")
	spec := "func Id(x int) int { ensures result == x }\n"
	write(filepath.Join(work, "main.goverify"), "package app\n"+spec)
	dep := filepath.Join(work, "links", pkg)
	write(filepath.Join(dep, "lib.goverify"), "package lib\n"+spec)
	args := func(cmd string) []string { return []string{cmd, "--workspace", work, "--link", pkg, dir} }
	projectOutput(t, verified, args("generate")...)
	for _, file := range []string{"proofs", ".goverify", "lib/proofs", "lib/.goverify", "lean-toolchain", "lakefile.toml"} {
		if _, err := os.Stat(filepath.Join(dir, file)); !os.IsNotExist(err) {
			t.Fatalf("workspace generation touched upstream %s", file)
		}
	}
	proof := filepath.Join(dep, "proofs", "Id.lean")
	original := contents(t, proof)
	containsAll(t, original, "import Generated.links.example_2eorg.app.lib.Id")
	expect(t, unsupported, "missing extern func", func() { run([]string{"generate", "--func", "Id", "--workspace", work, dir}) })
	expect(t, invalid, "--link requires", func() { run([]string{"generate", "--link", pkg, dir}) })
	if testing.Short() {
		return
	}
	// Reuse the same Lake cache across all edits to exercise invalidation.
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=1")
	write(proof, original+"\n#check noSuchTheorem\n")
	containsAll(t, projectOutput(t, unproved, args("check")...), "dependency linked "+pkg+".Id", "noSuchTheorem")
	write(proof, original)
	edit(t, lib, "return x", "return x+1")
	containsAll(t, projectOutput(t, unproved, args("check")...), "missing or stale")
	projectOutput(t, verified, args("generate")...)
	containsAll(t, projectOutput(t, unproved, args("check")...), "dependency linked "+pkg+".Id")
}

func TestLocalArrayRejections(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.org/view\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "view.go"), `package view
func Address() { var x [4]int; p := &x; _ = x[:]; _ = p }
func Copy() { var a [4]byte; var b [4]byte; a=b; _=a[:] }
func Read() { var a [4]byte; b := a; _=a[:]; _ = b }
func Field(s struct{ x [4]int }) { _ = s.x[:] }
`)
	write(filepath.Join(dir, "view.goverify"), `package view
`)
	s := load(dir, "")
	s.safety = true
	expect(t, unsupported, "a local array whose address isn't taken", func() { s.translate("Address") })
	expect(t, unsupported, "a local array whose address isn't taken", func() { s.translate("Field") })
	expect(t, unsupported, "copying a local array that is also sliced", func() { s.translate("Copy") })
	expect(t, unsupported, "copying a local array that is also sliced", func() { s.translate("Read") })
}
