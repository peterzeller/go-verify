package main

import (
	"crypto/sha256"
	"encoding/hex"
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
		t.Fatal("encoding/hex differs from Go 1.24.4; review the model before updating the source pin")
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

// Encode follows from its loop invariant alone. The other proofs name the
// digits that decide a condition.
func TestHexProof(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := hexFixture(t)
	hexClients(t, root)
	s := load(root, "")
	c := fixtureChecker(t, s)
	for name, want := range map[string]string{"Encode": "", "Decode": "ErrLength", "roundTrip": "", "decodeOK": ""} {
		t.Run(name, func(t *testing.T) {
			a := s.translate(name)
			if got := strings.Join(a.program.Sentinels, ","); got != want {
				t.Fatalf("%s assumes %q, want %q", name, got, want)
			}
			if name == "Encode" || name == "decodeOK" {
				expect(t, verified, "", func() { c.proveAutomatic(a) })
				return
			}
			proof := contents(t, "testdata/hex/proofs/"+name+".lean")
			expect(t, verified, "", func() { c.prove(a, name, []byte(proof)) })
		})
	}
	// These declarations go through the ordinary translator and audit.
	safe := load(root, "")
	safe.safety = true
	c = fixtureChecker(t, safe)
	for _, name := range []string{"EncodedLen", "DecodedLen", "toChar"} {
		t.Run(name, func(t *testing.T) {
			expect(t, verified, "", func() { c.proveAutomatic(safe.translate(name)) })
		})
	}
	t.Run("reject wrong digit", func(t *testing.T) {
		root := hexFixture(t)
		edit(t, filepath.Join(root, "hex.goverify"), "return 'a' + (n - 10)", "return 'A' + (n - 10)")
		s := load(root, "")
		expect(t, unproved, openCondition, func() { fixtureChecker(t, s).proveSteps(s.translate("Encode")) })
	})
}

// Compare Go with the translated programs on every return path, both empty
// loops and bytes that must not change.
func TestHexDifferential(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := hexFixture(t)
	hexClients(t, root)
	numbers := func(data string) string { return strings.ReplaceAll(fmt.Sprint([]byte(data)), " ", ",") }
	run := func(name string, samples ...string) {
		for _, src := range samples {
			dst := strings.Repeat("c", 2*len(src)+1)
			input := fmt.Sprintf(`{"dst":%s,"src":%s}`, numbers(dst), numbers(src))
			log := projectOutput(t, verified, "test", "--differential", "--func", name, "--case", input, root)
			containsAll(t, log, "TESTED 1 cases, 0 discarded", "(0 incomplete)")
		}
	}
	run("Encode", "", "\x00\x01\x7f\x80\xff")
	run("decodeOK", "", "00aBff", "00!0", "00F!", "00f", "00\xff")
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
		tr := testWorkers(t, "", root, name, false)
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
