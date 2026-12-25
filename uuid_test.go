package main

import (
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pborman/uuid"
)

func TestUUIDNative(t *testing.T) {
	for _, n := range []int{0, 1, 15, 16, 17, 32} {
		u := make(uuid.UUID, n)
		for i := range u {
			u[i] = byte(i * 17)
		}
		text, err := u.MarshalText()
		if err != nil {
			t.Fatal(err)
		}
		if n != 16 {
			if text != nil || u.String() != "" {
				t.Fatalf("invalid length %d produced %q, %q", n, text, u.String())
			}
			continue
		}
		const want = "00112233-4455-6677-8899-aabbccddeeff"
		if string(text) != want || cap(text) != 36 || u.String() != want {
			t.Fatalf("got %q, %q", text, u.String())
		}
		text[0] = '!'
		if u.String() != want {
			t.Fatal("returned bytes alias the receiver")
		}
	}
}

// Copy the contracts and the saved proof outside both the read-only module
// cache and GOROOT. The other proofs are automatic.
func uuidWorkspace(t *testing.T, dir string) {
	t.Helper()
	root := "testdata/uuid/"
	common := contents(t, root+"format.goverify")
	for _, file := range []string{"uuid.goverify", "marshal.goverify"} {
		write(filepath.Join(dir, file), common+contents(t, root+file))
	}
	write(filepath.Join(dir, "proofs", "encodeHex.lean"), contents(t, root+"encodeHex.lean"))
	write(filepath.Join(dir, "links", "encoding", "hex", "hex.goverify"), contents(t, "testdata/hex/hex.goverify"))
}

// checkLinked runs the ordinary project check of one package and its linked
// dependencies. It passes the traversal a fixture's Lake package in place of
// the CLI's private one, so CI can restore the build and share the core library.
// It returns the modules whose objects Lake left alone and those it wrote.
func checkLinked(t *testing.T, want int, fixture, work, link, dir string) (log string, reused, built []string) {
	t.Helper()
	lake := fixtureLake(t, fixture)
	before := lakeObjects(t, lake)
	work, err := filepath.Abs(work)
	if err != nil {
		t.Fatal(err)
	}
	out, err := os.Create(filepath.Join(t.TempDir(), "output"))
	if err != nil {
		t.Fatal(err)
	}
	defer out.Close()
	v := invocation{command: "check", verbose: true, links: linkOptions{dir: work, paths: []string{link}}}
	v.projects = map[string]*lakeProject{work: lake}
	var got int
	saved := os.Stdout
	os.Stdout = out
	d := diagnose(func() { got = v.project(dir, false, "") })
	os.Stdout = saved
	log = contents(t, out.Name())
	if d.status != 0 || got != want {
		t.Fatalf("check %s: want %d, got %d (diagnostic %+v)\n%s", dir, want, got, d, log)
	}
	if v.tmp != "" {
		os.RemoveAll(v.tmp)
		t.Fatalf("expected Lake to check every proof\n%s", log)
	}
	after := lakeObjects(t, lake)
	for _, mod := range slices.Sorted(maps.Keys(after)) {
		if stamp, ok := before[mod]; ok && stamp.Equal(after[mod]) {
			reused = append(reused, mod)
		} else {
			built = append(built, mod)
		}
	}
	return log, reused, built
}

// Lake keeps the modification time of an object it does not rebuild, and
// so does the archive that carries the build between CI runs.
func lakeObjects(t *testing.T, l *lakeProject) map[string]time.Time {
	t.Helper()
	root := filepath.Join(l.dir, ".lake", "build", "lib", "lean")
	objects := map[string]time.Time{}
	err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".olean" {
			return err
		}
		info, err := entry.Info()
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(root, strings.TrimSuffix(path, ".olean"))
		objects[strings.ReplaceAll(filepath.ToSlash(rel), "/", ".")] = info.ModTime()
		return err
	})
	if err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	return objects
}

func TestUUIDProof(t *testing.T) {
	data, err := exec.Command("go", "list", "-m", "-f", "{{if not .Replace}}{{.Version}} {{.Dir}}{{end}}", "github.com/pborman/uuid").Output()
	if err != nil {
		t.Fatal(err)
	}
	path, ok := strings.CutPrefix(strings.TrimSpace(string(data)), "v1.2.1 ")
	if !ok || path == "" {
		t.Fatalf("expected pborman/uuid v1.2.1, got %q", data)
	}
	dir := t.TempDir()
	if export := os.Getenv("GOVERIFY_UUID_WORKSPACE"); export != "" {
		if err := os.Mkdir(export, 0700); err != nil {
			t.Fatal(err)
		}
		dir = export
	}
	uuidWorkspace(t, dir)
	opts := []string{"--workspace", dir, "--link", "encoding/hex"}
	runUUID := func(command string, extra ...string) string {
		t.Helper()
		args := append([]string{command}, opts...)
		args = append(args, extra...)
		return projectOutput(t, verified, append(args, path)...)
	}
	log := runUUID("generate", "--verbose")
	containsAll(t, log, "selected=3", "generated=3", "Generated.links.encoding.hex.Encode")
	quiet := runUUID("generate")
	want := "Generated proofs in " + filepath.Join(dir, "links/encoding/hex/proofs") + "\n" +
		"Generated proofs in " + filepath.Join(dir, "proofs") + "\n"
	if quiet != want {
		t.Fatalf("want %q, got %q", want, quiet)
	}
	manifest := contents(t, filepath.Join(dir, ".goverify", "encodeHex", "manifest.json"))
	containsAll(t, manifest, `"Name": "linked encoding/hex.Encode"`, `"Assumed": false`)
	if strings.Count(manifest, "linked encoding/hex.Encode") != 1 {
		t.Fatal(manifest)
	}
	if testing.Short() {
		return
	}
	// Exercise the actual linked command trees as well as native Go. The
	// differential worker cannot yet serialize MarshalText's error result.
	const input = `[0,17,34,51,68,85,102,119,136,153,170,187,204,221,238,255]`
	const tested = "TESTED 1 cases, 0 discarded, 0 untested clauses"
	containsAll(t, runUUID("test", "--func", "UUID.String", "--differential", "--case", `{"uuid":`+input+"}"), tested, "0 incomplete")
	for _, test := range []struct{ name, input string }{
		{"UUID.MarshalText", `{"u":` + input + "}"},
		{"encodeHex", `{"uuid":` + input + `,"dst":[` + strings.Repeat("77,", 36) + "88,99]}"},
	} {
		containsAll(t, runUUID("test", "--func", test.name, "--case", test.input), tested)
	}
	accepted := func(log string) {
		t.Helper()
		for _, name := range []string{"encodeHex", "(UUID).MarshalText", "(UUID).String"} {
			containsAll(t, log, "VERIFIED github.com/pborman/uuid."+name+"\n")
		}
		containsAll(t, log, "verified=3")
	}
	// CI reuses unchanged proofs through Lake. Runs without the fixture cache
	// and pushes to main check every proof from scratch.
	cached := os.Getenv("GOVERIFY_TEST_LAKE") == "1"
	if !cached || os.Getenv("GOVERIFY_UUID_CLEAN") == "1" {
		accepted(runUUID("check", "--verbose", "--no-cache"))
	}
	if cached {
		log, reused, built := checkLinked(t, verified, t.Name(), dir, "encoding/hex", path)
		accepted(log)
		if !slices.Contains(slices.Concat(reused, built), "Audit.links.encoding.hex.Encode") {
			t.Fatal("missing the audit of the linked hex.Encode")
		}
		t.Logf("Lake reused %d modules %v, built %d %v", len(reused), reused, len(built), built)
	}
	t.Log("Verified all three UUID targets in", dir)
}

// A changed contract of a linked package must invalidate its caller, whose own
// source and saved proof stay the same. The old audits remain on disk in every
// step. Clean checks of the same inputs must agree with the reused build.
func TestLinkedReuse(t *testing.T) {
	if testing.Short() || os.Getenv("GOVERIFY_TEST_LAKE") != "1" {
		t.Skip("needs the Lake fixtures, set GOVERIFY_TEST_LAKE=1")
	}
	dir, work := t.TempDir(), t.TempDir()
	const link = "example.org/app/lib"
	write(filepath.Join(dir, "go.mod"), "module example.org/app\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "app.go"), `package app
import "example.org/app/lib"
func Same(x int) int { return lib.Id(x) }
`)
	write(filepath.Join(dir, "lib", "lib.go"), "package lib\nfunc Id(x int) int { return x }\n")
	write(filepath.Join(work, "app.goverify"), "package app\nfunc Same(x int) int { ensures result == x }\n")
	contract := func(ensures string) {
		write(filepath.Join(work, "links", link, "lib.goverify"), "package lib\nfunc Id(x int) int { ensures "+ensures+" }\n")
	}
	cli := func(want int, args ...string) string {
		t.Helper()
		return projectOutput(t, want, append(args, "--workspace", work, "--link", link, dir)...)
	}
	const caller, callee = "Audit.Same", "Audit.links.example_2eorg.app.lib.Id"
	check := func(want int, fragments ...string) (built []string) {
		t.Helper()
		log, reused, built := checkLinked(t, want, t.Name(), work, link, dir)
		containsAll(t, log, fragments...)
		if want != verified && strings.Contains(log, "VERIFIED") {
			t.Fatalf("accepted a stale result:\n%s", log)
		}
		objects := slices.Concat(reused, built)
		if !slices.Contains(objects, caller) || !slices.Contains(objects, callee) {
			t.Fatalf("expected the earlier audits on disk, got %v", objects)
		}
		return built
	}

	// Warm the cache. An unchanged check must not rebuild anything.
	contract("result == x")
	cli(verified, "generate")
	check(verified, "VERIFIED example.org/app.Same")
	if built := check(verified, "VERIFIED example.org/app.Same"); len(built) != 0 {
		t.Fatalf("Lake rebuilt unchanged modules %v", built)
	}
	cli(verified, "check", "--no-cache")

	// The weaker contract still holds for Id but no longer implies Same.
	contract("result >= x")
	check(invalid, "missing or stale")
	cli(verified, "generate")
	if built := check(unproved, "UNPROVED example.org/app.Same", openCondition); !slices.Contains(built, callee) || slices.Contains(built, caller) {
		t.Fatalf("expected a new audit of only the linked function, built %v", built)
	}
	containsAll(t, cli(unproved, "check", "--no-cache"), openCondition)

	// The contradictory contract implies Same but does not hold for Id.
	contract("result == x && result != x")
	cli(verified, "generate")
	if built := check(unproved, "dependency linked "+link+".Id", openCondition); !slices.Contains(built, caller) || slices.Contains(built, callee) {
		t.Fatalf("expected a new audit of only the caller, built %v", built)
	}
	containsAll(t, cli(unproved, "check", "--no-cache"), "dependency linked "+link+".Id")

	contract("result == x")
	cli(verified, "generate")
	check(verified, "VERIFIED example.org/app.Same")
}
