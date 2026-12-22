package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/constant"
	"go/types"
	"os"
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

func hexTables(s *source) string {
	var tables strings.Builder
	fmt.Fprintln(&tables, "import Memory\nnamespace HexProof")
	for _, table := range []struct{ goName, leanName string }{
		{"hextable", "alphabet"}, {"reverseHexTable", "reverseTable"},
	} {
		c := s.pkg.Scope().Lookup(table.goName).(*types.Const)
		fmt.Fprintf(&tables, "def %s : GV.Bytes := %s\n", table.leanName, hexBytes([]byte(constant.StringVal(c.Val()))))
	}
	fmt.Fprintln(&tables, "end HexProof")
	return tables.String()
}

func TestHexProof(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	s := load(hexFixture(t), "")
	t.Run("codec", func(t *testing.T) {
		var lake *lakeProject
		var dir string
		if os.Getenv("GOVERIFY_TEST_LAKE") == "1" {
			lake = fixtureLake(t, "TestHexProof-codec")
			dir = lake.dir
		} else {
			dir = t.TempDir()
			installLibrary(dir)
		}
		stage := func(mod, data string) {
			writeChanged(modulePath(dir, mod, ".lean"), data)
			if lake == nil {
				compile(dir, mod, failure)
			}
		}
		stage("Generated.HexTables", hexTables(s))
		codecs := []string{"Encode", "Decode"}
		for _, name := range codecs {
			a := s.translate(name)
			want := ""
			if name == "Decode" {
				want = "ErrLength"
			}
			if got := strings.Join(a.program.Sentinels, ","); got != want {
				t.Fatalf("%s assumes %q, want %q", name, got, want)
			}
			stage("Generated."+name, a.module())
		}
		for _, mod := range []string{"HexSpec", "HexProgram", "HexLemmas", "HexContract", "HexEncode", "HexDecode", "HexRoundTrip"} {
			stage("Proof."+mod, contents(t, filepath.Join("testdata", "hex", mod+".lean")))
		}
		stage("Generated.Execute", contents(t, "lean/Execute.lean"))
		stage("Proof.HexDiff", contents(t, "testdata/hex/HexDiff.lean"))
		// Each generated module exports its own program. Audit it in isolation,
		// including the stronger statement about exactly that program's body.
		for _, name := range codecs {
			box, spec := "GV.word", "encodeSpec"
			if name == "Decode" {
				box, spec = "pack", "decodeSpec"
			}
			imports := "import Generated." + name + "\nimport Proof.Hex" + name + "\nimport Proof.HexRoundTrip\nimport Proof.HexDiff\n"
			claim := fmt.Sprintf("\nopen HexProof\ntheorem checkedCodec : GV.Mem.TotalCorrect (strengthened program %s %s) := %s_correct\n", spec, box, strings.ToLower(name))
			stage("Audit."+name, imports+audit+claim+contents(t, "testdata/hex/HexAudit.lean")+hexObservations(t, name == "Encode"))
		}
		if lake != nil {
			if log, err := lake.build("Audit", codecs, false); err != nil {
				t.Fatalf("hex audit: %v\n%s", err, log)
			}
		}
	})
	// These declarations go through the ordinary translator and audit.
	s.safety = true
	c := fixtureChecker(t, s)
	for _, name := range []string{"EncodedLen", "DecodedLen", "toChar"} {
		t.Run(name, func(t *testing.T) {
			expect(t, verified, "", func() { c.proveAutomatic(s.translate(name)) })
		})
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
	edit(t, spec, "isError(err, InvalidByteError, src[i+1])", "isError(err, InvalidByteError, src[i])")
	check("Decode", "failed", "00F!")
}

func hexBytes(data []byte) string {
	return strings.ReplaceAll(fmt.Sprint(data), " ", ", ")
}

// Feed observations of the real functions to the concrete GV.Mem interpreter.
// Include every return path, both empty loops and a clobbered unread byte.
func hexObservations(t *testing.T, encode bool) string {
	var out strings.Builder
	for _, tc := range []struct {
		encode bool
		src    string
		offset int // -1 for separate buffers
	}{
		{true, "", -1}, {true, "\x00\x01\x7f\x80\xff", -1},
		{false, "", -1}, {false, "00aBff", -1}, {false, "00aBff", 0},
		{false, "00!0", -1}, {false, "00F!", -1}, {false, "00f", -1},
		{false, "00\xff", -1}, {false, "0042", 2},
	} {
		if tc.encode != encode {
			continue
		}
		box := "HexProof.pack"
		if encode {
			box = "(fun r => GV.word r.1)"
		}
		src := []byte(tc.src)
		offset := "none"
		var n int
		var err error
		var dst []byte
		if tc.encode {
			dst = bytes.Repeat([]byte{99}, 2*len(src)+1)
			n = hex.Encode(dst, src)
		} else {
			dst = bytes.Repeat([]byte{99}, len(src)/2+1)
			if tc.offset >= 0 {
				offset = fmt.Sprintf("(some %d)", tc.offset)
				dst = src[tc.offset:][:len(src)/2]
			}
			n, err = hex.Decode(dst, src)
		}
		status := "none"
		if err == hex.ErrLength {
			status = "some .length"
		} else if b, ok := err.(hex.InvalidByteError); ok {
			status = fmt.Sprintf("some (.invalid %d)", byte(b))
		} else if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&out, "\n#eval HexProof.compareGo program.body %s %s %s (%d, %s) %s\n",
			box, hexBytes([]byte(tc.src)), offset, n, status, hexBytes(dst))
	}
	return out.String()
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
