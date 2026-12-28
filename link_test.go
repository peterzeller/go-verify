package main

import (
	"os"
	"path/filepath"
	"testing"
)

// Use the same function name at both ends of a package boundary. A result
// cache keyed only by local function name would miss the broken callee.
func TestLinkedProofs(t *testing.T) { linkedProofs(t, "lean") }

func linkedProofs(t *testing.T, backend string) {
	root := copyProject(t, "linked", backend)
	dir, work := filepath.Join(root, "src"), filepath.Join(root, "work")
	const pkg = "example.org/app/lib"
	lib := filepath.Join(dir, "lib", "lib.go")
	dep := filepath.Join(work, "links", pkg)
	args := func(cmd string) []string { return []string{cmd, "--workspace", work, "--link", pkg, dir} }
	projectOutput(t, verified, args("generate")...)
	for _, file := range []string{"proofs", ".goverify", "lib/proofs", "lib/.goverify", "lean-toolchain", "lakefile.toml"} {
		if _, err := os.Stat(filepath.Join(dir, file)); !os.IsNotExist(err) {
			t.Fatalf("workspace generation touched upstream %s", file)
		}
	}
	proof := filepath.Join(dep, "proofs", "Id."+backend)
	original := contents(t, proof)
	if backend == "antt" {
		containsAll(t, original, "use goverify.Generated.links_example_2eorg_app_lib_Id")
	} else {
		containsAll(t, original, "import Generated.links.example_2eorg.app.lib.Id")
	}
	expect(t, unsupported, "missing extern func", func() { run([]string{"generate", "--func", "Id", "--workspace", work, dir}) })
	expect(t, invalid, "--link requires", func() { run([]string{"generate", "--link", pkg, dir}) })
	if testing.Short() {
		return
	}
	// Reuse the same cache across all edits to exercise invalidation.
	integrationCache(t)
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=1")
	write(proof, original+brokenDeclaration(backend, "noSuchTheorem"))
	containsAll(t, projectOutput(t, unproved, args("check")...), "dependency linked "+pkg+".Id", "noSuchTheorem")
	write(proof, original)
	if backend == "antt" {
		main := filepath.Join(dir, "main.go")
		edit(t, main, "return other.Id(x)", "return other.Id(x)+1")
		containsAll(t, projectOutput(t, unproved, args("check")...), "main.go", "antt Proof or Audit")
		edit(t, main, "return other.Id(x)+1", "return other.Id(x)")
	}
	edit(t, lib, "return x", "return x+1")
	if backend == "lean" {
		containsAll(t, projectOutput(t, unproved, args("check")...), "missing or stale")
	} else {
		containsAll(t, projectOutput(t, unproved, args("check")...), "dependency linked "+pkg+".Id", "antt Proof or Audit")
	}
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
