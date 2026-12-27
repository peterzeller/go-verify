package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func namedFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.org/named\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "id.go"), `package named
func Id(x int) int { return x }
func Use(x int) int { return Id(x) }
func Default(x int) int { return Id(x) }
`)
	write(filepath.Join(dir, "id.goverify"), `package named
func Id(x int) int {}
func Id(x int) int spec safety {}
func Id(x int) int spec functional { ensures result == x }
func Use(x int) int spec safety { uses Id.safety }
func Use(x int) int spec functional { uses Id.functional ensures result == x }
func Default(x int) int {}
`)
	return dir
}

func TestNamedContracts(t *testing.T) {
	dir := namedFixture(t)
	quiet := projectOutput(t, verified, "generate", "--func", "Use", "--spec", "safety", dir)
	if want := "Generated proofs in " + filepath.Join(dir, "proofs") + "\n"; quiet != want {
		t.Fatalf("want %q, got %q", want, quiet)
	}
	log := projectOutput(t, verified, "generate", "--verbose", "--func", "Use", "--spec", "safety", dir)
	containsAll(t, log, "Generated.Id_40safety", "Generated.Use_40safety", "Uses Id.safety")
	if _, err := os.Stat(filepath.Join(dir, "proofs", "Id@functional.lean")); !os.IsNotExist(err) {
		t.Fatal("focused generation touched the other spec")
	}
	proof := filepath.Join(dir, "proofs", "Id@safety.lean")
	write(proof, "owned by user")
	log = projectOutput(t, verified, "generate", "--verbose", "--all-specs", dir)
	containsAll(t, log, "declarations=3 selected=3 unspecified=0 generated=6 specifications=6",
		"GENERATED "+proof+" (example.org/named.Id [spec safety])",
		"GENERATED "+filepath.Join(dir, "proofs", "Id@functional.lean")+" (example.org/named.Id [spec functional])")
	if strings.Count(log, "Generated "+filepath.Join(dir, ".goverify", "Id@safety", "Generated.lean")) != 1 {
		t.Fatal("regenerated a shared helper", log)
	}
	if contents(t, proof) != "owned by user" {
		t.Fatal("regeneration overwrote a named proof")
	}
	for fn, helper := range map[string]string{"Default": "Id", "Use@safety": "Id@safety", "Use@functional": "Id@functional"} {
		manifest := contents(t, filepath.Join(dir, ".goverify", fn, "manifest.json"))
		containsAll(t, manifest, `"Name": "`+helper+`"`, `"Assumed": false`)
	}
	containsAll(t, projectOutput(t, verified, "generate", "--verbose", "--func", "Id", "--all-specs", dir), "declarations=1 selected=1", "generated=3")
	containsAll(t, projectOutput(t, verified, "generate", "--verbose", "--spec", "functional", dir), "selected=2 unspecified=1 generated=2")
	containsAll(t, projectOutput(t, verified, "generate", "--verbose", "--safety", dir), "Id [spec safety]", "selected=3 unspecified=0 generated=3")
	containsAll(t, projectOutput(t, invalid, "generate", "--verbose", "--spec", "missing", dir), "no functions selected")
	for _, tc := range []struct {
		args    []string
		message string
	}{
		{[]string{"--func", "Id", "--spec", "missing"}, "no matching contract"},
		{[]string{"--func", "Use"}, "select a named contract"},
		{[]string{"--spec", "../bad"}, "--spec"},
		{[]string{"--spec", "safety", "--all-specs"}, "choose only one"},
		{[]string{"--spec", "safety", "--safety"}, "choose only one"},
	} {
		expect(t, invalid, tc.message, func() { run(append(append([]string{"generate"}, tc.args...), dir)) })
	}
}

func TestNamedContractDiagnostics(t *testing.T) {
	for _, tc := range []struct{ from, to, message string }{
		{"spec functional", "spec safety", "duplicate declaration"},
		{"uses Id.safety", "uses Id.safety uses Id.functional", "duplicate uses"},
		{"uses Id.safety", "uses Typo.safety", "unused uses"},
		{"uses Id.safety", "uses Id.missing", "no matching contract"},
		{"uses Id.safety", "uses Id.safety assumes Id", "conflicts with assumes"},
		{"uses Id.safety", "uses Id.safety unreachable Id", "unreachable"},
		{"func Use(x int) int spec safety", "func Unknown(x int) int spec safety", "no matching Go function"},
	} {
		dir := namedFixture(t)
		edit(t, filepath.Join(dir, "id.goverify"), tc.from, tc.to)
		containsAll(t, projectOutput(t, invalid, "generate", "--verbose", "--safety", dir), tc.message)
	}
}

// Two callers use different contracts of the same Go object. A bad proof
// must invalidate only the matching dependency, even after a cached success.
func TestNamedProofIsolation(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := namedFixture(t)
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	projectOutput(t, verified, "generate", "--verbose", dir)
	check := func(status int) string {
		t.Helper()
		return projectOutput(t, status, "check", "--verbose", "--func", "Use", "--all-specs", dir)
	}
	containsAll(t, check(verified), "verified=2", "verified-functions=1")
	proof := filepath.Join(dir, "proofs", "Id@functional.lean")
	good := contents(t, proof)
	write(proof, good+"\n#check noSuchNamedProof\n")
	log := check(unproved)
	containsAll(t, log, "VERIFIED example.org/named.Use [spec safety]", "UNPROVED example.org/named.Use [spec functional]", "dependency Id@functional", "noSuchNamedProof")
	write(proof, good)
	containsAll(t, check(verified), "verified=2", "verified-functions=1")
	// The same helper with a weaker postcondition cannot justify the
	// functional caller, even though its own safety proof succeeds.
	edit(t, filepath.Join(dir, "id.goverify"), "uses Id.functional", "uses Id.safety")
	containsAll(t, check(invalid), "missing or stale")
	projectOutput(t, verified, "generate", "--verbose", "--func", "Use", "--spec", "functional", dir)
	containsAll(t, check(unproved), "verified=1 unproved=1", "verified-functions=0")
}

func TestNamedPropertyReplay(t *testing.T) {
	if testing.Short() {
		t.Skip("native worker")
	}
	dir := namedFixture(t)
	edit(t, filepath.Join(dir, "id.goverify"), "ensures result == x", "ensures result != x")
	log := projectOutput(t, unproved, "test", "--func", "Id", "--spec", "functional", "--case", `{"x":0}`, dir)
	containsAll(t, log, "COUNTEREXAMPLE", "--func Id --spec functional")
	if strings.Contains(log, "--func Id@") {
		t.Fatal(log)
	}
}

func TestNamedLinkedContracts(t *testing.T) {
	dir, work := t.TempDir(), t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.org/app\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "lib", "lib.go"), "package lib\nfunc Id(x int) int { return x }\n")
	write(filepath.Join(dir, "app.go"), `package app
import other "example.org/app/lib"
func Id(x int) int { return other.Id(x) }`)
	write(filepath.Join(work, "app.goverify"), `package app
func Id(x int) int spec resultOnly {
    uses "example.org/app/lib".Id.identity
    ensures result == x
}`)
	write(filepath.Join(work, "links", "example.org/app/lib", "lib.goverify"), `package lib
func Id(x int) int spec identity { ensures result == x }
func Id(x int) int spec other {}
`)
	log := projectOutput(t, verified, "generate", "--verbose", "--workspace", work, "--link", "example.org/app/lib", "--spec", "resultOnly", dir)
	containsAll(t, log, "Generated.links.example_2eorg.app.lib.Id_40identity")
	manifest := contents(t, filepath.Join(work, ".goverify", "Id@resultOnly", "manifest.json"))
	containsAll(t, manifest, `"Name": "linked example.org/app/lib.Id@identity"`, `"Assumed": false`)
}

func TestNamedLoopContracts(t *testing.T) {
	dir := fixture(t, "indexed")
	path := filepath.Join(dir, "example.goverify")
	edit(t, path, "func Min(xs []int) int {", "func Min(xs []int) int spec functional {")
	base := contents(t, path)
	header := `
func Min(xs []int) int spec safety {
    requires len(xs) > 0
    borrows read(xs)
`
	// The functional contract's measure cannot discharge the safety obligation.
	write(path, base+header+"}\n")
	containsAll(t, projectOutput(t, invalid, "generate", "--verbose", dir), "Min [spec functional]", "Min [spec safety]", "missing loop contract")
	write(path, base+header+`
    at loop 1 {
        invariant 1 <= i && i <= len(xs)
        decreases integer(len(xs)) - i + 1
    }
}`)
	s := load(dir, "")
	safe := s.translate("Min@safety")
	full := s.translate("Min@functional")
	if len(safe.binding.d.annotations[0].invariants) != 1 || len(full.binding.d.annotations[0].invariants) != 2 {
		t.Fatal("loop invariants crossed spec boundaries")
	}
	containsAll(t, strings.Join(safe.sites, "\n"), "- i + 1")
	if strings.Contains(strings.Join(full.sites, "\n"), "- i + 1") {
		t.Fatal("functional contract used the safety measure")
	}
}

func TestNamedImplicitCaller(t *testing.T) {
	dir := namedFixture(t)
	edit(t, filepath.Join(dir, "id.goverify"), "func Default(x int) int {}", "")
	projectOutput(t, verified, "generate", "--verbose", "--safety", dir)
	manifest := contents(t, filepath.Join(dir, ".goverify", "Default", "manifest.json"))
	containsAll(t, manifest, `"ImplicitSafety": true`, `"Name": "Id@safety"`)
}
