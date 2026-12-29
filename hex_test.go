package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

// Use the original standard library source in a temporary module. Never
// generate files inside GOROOT.
func hexFixture(t *testing.T) string {
	t.Helper()
	source := contents(t, filepath.Join(runtime.GOROOT(), "src/encoding/hex/hex.go"))
	const reviewed = "b3344957ddc5d4090972f94b552a5a7a5bdfb8174a189df033adb0ede97002ba"
	if fmt.Sprintf("%x", sha256.Sum256([]byte(source))) != reviewed {
		t.Fatal("encoding/hex differs from the reviewed source of Go 1.24.4 to 1.26; run with GOTOOLCHAIN=go1.26.0, or review the model before updating the source pin")
	}
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module test.local/hex\n\ngo 1.24.4\n")
	write(filepath.Join(root, "hex.go"), source)
	write(filepath.Join(root, "hex.goverify"), contents(t, "testdata/hex/hex.goverify"))
	return root
}

// hexClients adds two functions that call the codec.
func hexClients(t *testing.T, root string) {
	t.Helper()
	for _, file := range []string{"client.go", "client.goverify"} {
		write(filepath.Join(root, file), contents(t, "testdata/hex/"+file))
	}
}

// The proofs compare the program's tables with the digits of the contract.
func TestHexProof(t *testing.T) {
	needsAntt(t)
	root := hexFixture(t)
	hexClients(t, root)
	s := load(root, "")
	for name, want := range map[string]string{"Encode": "", "Decode": "ErrLength", "roundTrip": "", "decodeOK": ""} {
		t.Run(name, func(t *testing.T) {
			if got := strings.Join(s.translate(name).program.Sentinels, ","); got != want {
				t.Fatalf("%s assumes %q, want %q", name, got, want)
			}
			proveSaved(t, s, name)
		})
	}
	// These declarations go through the ordinary translator and audit.
	safe := load(root, "")
	safe.safety = true
	for _, name := range []string{"EncodedLen", "DecodedLen", "toChar"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, safe, name) })
	}
}

// Exercise every return path, empty inputs and untouched destination bytes.
func hexCases(t *testing.T, run func(name string, src, dst []uint64)) {
	t.Helper()
	var vectors map[string][][]uint64
	if err := json.Unmarshal([]byte(contents(t, "testdata/hex/differential.json")), &vectors); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"Encode", "decodeOK"} {
		if len(vectors[name]) == 0 {
			t.Fatal("missing hex cases for", name)
		}
		for _, src := range vectors[name] {
			dst := make([]uint64, 2*len(src)+1)
			for i := range dst {
				dst[i] = 99
			}
			run(name, src, dst)
		}
	}
}

// The translated program and the installed codec must agree on results and on
// every byte of the destination.
func anttHexDifferential(t *testing.T) {
	dir := hexFixture(t)
	hexClients(t, dir)
	project := modelProject(t.TempDir())
	workers := map[string]*testRun{}
	hexCases(t, func(name string, src, dst []uint64) {
		if workers[name] == nil {
			workers[name] = testWorkers(t, project, dir, name, true)
		}
		if o := workers[name].try(property.Case{"src": src, "dst": dst}); o.Kind != "ok" || o.failed() || o.incomplete != "" {
			t.Fatalf("%s(%v): %+v", name, src, o)
		}
	})
}

// Execute the actual sidecar via the independent native worker, including
// successful returns, both invalid positions, and both kinds of odd input.
func TestHexContracts(t *testing.T) {
	if testing.Short() {
		t.Skip("native Go worker")
	}
	root := hexFixture(t)
	spec := filepath.Join(root, "hex.goverify")
	check := func(name, want string, samples ...string) {
		t.Helper()
		tr := testWorkers(t, nil, root, name, false)
		if len(tr.adapter.Skipped) != 0 {
			t.Fatalf("%s skipped clauses %v", name, tr.adapter.Skipped)
		}
		for _, sample := range samples {
			src := make([]int, len(sample))
			for i, b := range []byte(sample) {
				src[i] = int(b)
			}
			dst := make([]int, 2*len(src)+1)
			for i := range dst {
				dst[i] = 99
			}
			if o := tr.try(property.Case{"dst": dst, "src": src}); o.Kind != want {
				t.Fatalf("%s(%q) expected %s, got %+v", name, sample, want, o)
			}
		}
	}
	check("Encode", "ok", "", "\x00\xab\xff")
	check("Decode", "ok", "", "aB00Ff", "00!0", "00F!", "00f", "00\xff")
	edit(t, spec, "return 'a' + (n - 10)", "return 'A' + (n - 10)")
	check("Encode", "failed", "\xab")
	edit(t, spec, "err == InvalidByteError(src[i+1])", "err == InvalidByteError(src[i])")
	check("Decode", "failed", "00F!")
}

// Cross-check the arithmetic specification against the installed package.
// An already decoded byte exercises the count and prefix on every error.
func TestHexNative(t *testing.T) {
	const alphabet = "0123456789abcdef"
	digit := func(b byte) int {
		if 'A' <= b && b <= 'F' {
			b += 'a' - 'A'
		}
		return strings.IndexByte(alphabet, b)
	}
	for i := range 256 {
		dst := [3]byte{0, 0, 99}
		n := hex.Encode(dst[:], []byte{byte(i)})
		if n != 2 || dst != [3]byte{alphabet[i/16], alphabet[i%16], 99} {
			t.Fatalf("Encode(%d) = %x, %d", i, dst, n)
		}
	}
	check := func(src []byte, count int, last byte, want error) {
		dst := [3]byte{99, 99, 99}
		n, err := hex.Decode(dst[:], src)
		if n != count || err != want || dst != [3]byte{0xab, last, 99} {
			t.Fatalf("Decode(%q) = %x, %d, %v; want count %d, last %d, error %v", src, dst, n, err, count, last, want)
		}
	}
	for i := range 256 {
		p := byte(i)
		hi := digit(p)
		var odd error = hex.ErrLength
		if hi < 0 {
			odd = hex.InvalidByteError(p)
		}
		check([]byte{'a', 'B', p}, 1, 99, odd)
		for j := range 256 {
			q := byte(j)
			lo := digit(q)
			src := []byte{'a', 'B', p, q}
			switch {
			case hi < 0:
				check(src, 1, 99, hex.InvalidByteError(p))
			case lo < 0:
				check(src, 1, 99, hex.InvalidByteError(q))
			default:
				check(src, 2, byte(16*hi+lo), nil)
			}
		}
	}
	if n, err := hex.Decode(nil, nil); n != 0 || err != nil || hex.Encode(nil, nil) != 0 {
		t.Fatal("empty input")
	}
}

// Counterexamples to dropping the destination size and separation premises.
func TestHexPreconditions(t *testing.T) {
	for name, call := range map[string]func(){
		"Encode": func() { hex.Encode(make([]byte, 1), []byte{0}) },
		"Decode": func() { hex.Decode(nil, []byte("00")) },
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Fatal("expected a short destination panic")
				}
			}()
			call()
		})
	}
	src := []byte("0042")
	if n, err := hex.Decode(src[2:], src); n != 1 || err != hex.InvalidByteError(0) {
		t.Fatalf("expected overwritten input at offset 2, got %d, %v", n, err)
	}
}
