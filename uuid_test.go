package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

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
	for _, name := range []string{"encodeHex", "UUID.MarshalText", "UUID.String"} {
		write(filepath.Join(dir, "proofs", name+".antt"), contents(t, root+"proofs/"+name+".antt"))
	}
	hex := filepath.Join(dir, "links", "encoding", "hex")
	write(filepath.Join(hex, "hex.goverify"), contents(t, "testdata/hex/hex.goverify"))
	// A linked package has a name of its own.
	proof := contents(t, "testdata/proofs/TestHexProof/Encode.antt")
	write(filepath.Join(hex, "proofs", "Encode.antt"), strings.ReplaceAll(proof, "goverify.Generated.", "goverify.Generated.links_encoding_hex_"))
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
	containsAll(t, runUUID("generate", "--verbose"), "selected=3", "generated=3")
	quiet := runUUID("generate")
	want := "Generated proofs in " + filepath.Join(dir, "links/encoding/hex/proofs") + "\n" +
		"Generated proofs in " + filepath.Join(dir, "proofs") + "\n"
	if quiet != want {
		t.Fatalf("want %q, got %q", want, quiet)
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
	needsAntt(t)
	log := runUUID("check", "--verbose")
	for _, name := range []string{"encodeHex", "(UUID).MarshalText", "(UUID).String"} {
		containsAll(t, log, "VERIFIED github.com/pborman/uuid."+name+"\n")
	}
	containsAll(t, log, "verified=3")
	proof := filepath.Join(dir, "links", "encoding", "hex", "proofs", "Encode.antt")
	write(proof, strings.Replace(contents(t, proof), "conditions w", "conditions _", 1))
	log = projectOutput(t, unproved, append(append([]string{"check"}, opts...), path)...)
	containsAll(t, log, "UNPROVED github.com/pborman/uuid.encodeHex dependency linked encoding/hex.Encode")
	t.Log("Verified all three UUID targets in", dir)
}

// A changed contract of a linked package must invalidate its caller, whose own
// source and saved proof stay the same, although antt has both in its cache.
func TestLinkedReuse(t *testing.T) {
	needsAntt(t)
	dir, work := t.TempDir(), t.TempDir()
	const link = "example.org/app/lib"
	write(filepath.Join(dir, "go.mod"), "module example.org/app\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "app.go"), `package app
import "example.org/app/lib"
func Same(x int) int { return lib.Id(x) }
`)
	write(filepath.Join(dir, "lib", "lib.go"), "package lib\nfunc Id(x int) int { return x }\n")
	write(filepath.Join(work, "app.goverify"), "package app\nfunc Same(x int) int { ensures result == x }\n")
	linked := filepath.Join(work, "links", link)
	contract := func(ensures string) {
		write(filepath.Join(linked, "lib.goverify"), "package lib\nfunc Id(x int) int { ensures "+ensures+" }\n")
	}
	const head = `from goverify.GV.Auto use routine
from goverify.GV.Proof use nothing, nothing_lent
from goverify.GV.Sound use Conditions
from goverify.GV.Steps use finishes
`
	write(filepath.Join(work, "proofs", "Same.antt"), head+`use goverify.Generated.Same as G
pub conditions : Conditions G.program
conditions w q args o start deps = (tt,
    λ requires. record {
      meets = deps;
      lent = nothing_lent;
      requires = λ _ _. tt;
      then = λ r later _ _ returned.
          finishes nothing λ back can. grind only (routine, returned.ensures);
    })
`)
	write(filepath.Join(linked, "proofs", "Id.antt"), head+`use goverify.Generated.links_example_2eorg_app_lib_Id as G
pub conditions : Conditions G.program
conditions w q args o start deps = (tt, λ requires. finishes nothing λ back can. grind only routine)
`)
	check := func(want int, fragments ...string) {
		t.Helper()
		log := projectOutput(t, want, "check", "--verbose", "--workspace", work, "--link", link, dir)
		containsAll(t, log, fragments...)
		if want != verified && strings.Contains(log, "VERIFIED") {
			t.Fatalf("accepted a stale result:\n%s", log)
		}
	}
	contract("result == x")
	check(verified, "VERIFIED example.org/app.Same")
	// The weaker contract still holds for Id but no longer implies Same.
	contract("result >= x")
	check(unproved, "UNPROVED example.org/app.Same", "proofs/Same.antt")
	// The contradictory contract implies Same but does not hold for Id.
	contract("result == x && result != x")
	check(unproved, "dependency linked "+link+".Id", "proofs/Id.antt")
	contract("result == x")
	check(verified, "VERIFIED example.org/app.Same")
}
