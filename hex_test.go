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

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/property"
	"github.com/peterzeller/go-verify/internal/property/worker"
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
}

// Compare Go with the translated programs on every return path, both empty
// loops and bytes that must not change.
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

// Keep the full Go vs Lean IR execution check. Reuse each compiled
// worker across its vectors instead of rebuilding both per sample.
func TestHexDifferential(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := hexFixture(t)
	hexClients(t, root)
	dir := t.TempDir()
	compileRunner(dir)
	workers := map[string]*testRun{}
	hexCases(t, func(name string, src, dst []uint64) {
		if workers[name] == nil {
			workers[name] = testWorkers(t, dir, root, name, true)
			if len(workers[name].adapter.Skipped) != 0 {
				t.Fatal(workers[name].adapter.Skipped)
			}
		}
		o := workers[name].try(property.Case{"dst": dst, "src": src})
		if o.Kind != "ok" || o.failed() || o.incomplete != "" {
			t.Fatalf("%s(%v): %+v", name, src, o)
		}
	})
}

// The antt backend has no concrete Go IR runner. Compare the installed
// Go codec against the translated sidecar's digit functions on the same
// inputs, including the bytes after the written prefix.
func anttHexDifferential(t *testing.T) {
	dir := hexFixture(t)
	hexClients(t, dir)
	c := &checker{}
	defer c.closeAntt()
	p := c.openAntt(dir)
	definitions := func() {
		s := load(dir, "")
		file := s.definitionFile(s.bind("Encode").spec)
		write(p.path("Generated", antt.DefinitionModule(file)), antt.Definitions(file))
	}
	definitions()
	var proof strings.Builder
	proof.WriteString(contents(t, "testdata/hex/Differential.antt"))
	list := func(bs []uint64) string {
		if len(bs) == 0 {
			return "[]"
		}
		return "[ " + strings.ReplaceAll(strings.Trim(fmt.Sprint(bs), "[]"), " ", ", ") + " ]"
	}
	workers := map[string]*testRun{}
	i := 0
	hexCases(t, func(name string, src, dst []uint64) {
		if workers[name] == nil {
			workers[name] = testWorkers(t, "", dir, name, false)
		}
		tr := workers[name]
		// Ask the native worker for precisely the words the Lean model
		// would have to reproduce, including the complete backing slice.
		request := struct {
			Case    property.Case
			Compare bool
		}{property.Case{"src": src, "dst": dst}, true}
		var reply worker.GVReply
		if err := tr.goWorker.Exchange(request, &reply, tr.timeout); err != nil {
			t.Fatal(err)
		}
		tr.validate(reply)
		results := 1
		if name == "decodeOK" {
			results = 2
		}
		// The six slice header words precede the backing bytes.
		if reply.Kind != "ok" || len(reply.Output) != results+6+len(dst) {
			t.Fatalf("%s(%v): %+v", name, src, reply)
		}
		out := reply.Output[results+6:]
		ok := results == 1 || reply.Output[1] == 1
		i++
		fmt.Fprintf(&proof, "\nsample%d : %s %s %s ≡ (%d, %t, %s)\nunfolding Z.computes add sub drop\nsample%d = refl\n", i, name, list(src), list(dst), reply.Output[0], ok, list(out), i)
	})
	path := p.path("Proof", "Differential")
	write(path, proof.String())
	p.list()
	if ok, log := p.run(path); !ok {
		t.Fatal(log)
	}
	edit(t, filepath.Join(dir, "hex.goverify"), "return 'a' + (n - 10)", "return 'A' + (n - 10)")
	definitions()
	if ok, log := p.run(path); ok || !strings.Contains(log, "sample2") {
		t.Fatal("missed uppercase encoding", log)
	}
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
