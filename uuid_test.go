package main

import (
	"fmt"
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

// Materialize the file-local predicates and shared proof lemmas once, outside
// both the read-only module cache and GOROOT. Never overwrite saved work.
func uuidWorkspace(t *testing.T, dir string) {
	t.Helper()
	root := "testdata/uuid/"
	common := contents(t, root+"format.goverify")
	for _, file := range []string{"uuid.goverify", "marshal.goverify"} {
		write(filepath.Join(dir, file), common+contents(t, root+file))
	}
	write(filepath.Join(dir, "proofs", "encodeHex.lean"), contents(t, root+"EncodeHex.lean"))
	for _, method := range []string{"String", "MarshalText"} {
		proof := "import Generated.UUID_2e" + method + "\n" + contents(t, root+"Buffer.lean") + "\n" + contents(t, root+method+".lean")
		write(filepath.Join(dir, "proofs", "UUID."+method+".lean"), proof)
	}

	// Reuse the same source pin, extracted constants and theorem as TestHexProof.
	// Each CLI proof is standalone, so inline the supporting modules.
	hexDir := filepath.Join(dir, "links", "encoding", "hex")
	write(filepath.Join(hexDir, "hex.goverify"), contents(t, "testdata/hex/hex.goverify"))
	var proof strings.Builder
	fmt.Fprintln(&proof, "import Generated.links.encoding.hex.Encode")
	parts := []string{hexTables(load(hexFixture(t), ""))}
	for _, part := range []string{"HexSpec", "HexProgram", "HexLemmas", "HexContract", "HexEncode"} {
		parts = append(parts, contents(t, "testdata/hex/"+part+".lean"))
	}
	for _, part := range parts {
		for line := range strings.SplitSeq(part, "\n") {
			if !strings.HasPrefix(line, "import ") {
				fmt.Fprintln(&proof, line)
			}
		}
	}
	write(filepath.Join(hexDir, "proofs", "Encode.lean"), proof.String())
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
	log := runUUID("generate")
	containsAll(t, log, "selected=3", "generated=3", "Generated.links.encoding.hex.Encode")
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
	log = runUUID("check")
	for _, name := range []string{"encodeHex", "(UUID).MarshalText", "(UUID).String"} {
		containsAll(t, log, "VERIFIED github.com/pborman/uuid."+name+"\n")
	}
	containsAll(t, log, "verified=3")
	t.Log("Verified all three UUID targets in", dir)
}
