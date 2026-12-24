package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestCodecValues(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module test.local/codec\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "codec.go"), `package codec
const bits = 8
const table = "\x80\xff"
func Shift(x int8, n uint64) (int8, byte, byte) {
    y := byte(x)
    y <<= n
    return x >> n, byte(x) >> n, y
}
func Wide() (int8, byte, byte) {
    x := int8(-2)
    n := uint64(1<<64 - 1)
    return x >> bits, byte(x) >> n, table[1] << n
}
func Unsafe(x byte, n int) byte { return x << n }
type Code byte
func (Code) Error() string { return "code" }
var Sentinel error = Code(5)
func Missing() error { return Sentinel }
func Assumed() error { return Sentinel }
func Box() error { return Code(0) }
func Empty() error { return nil }
func Ignore(err error) int { return 0 }
func Forward() (n int, err error) {
	n = 1
	if e := Box(); e != nil { return n, e }
	return 0, nil
}
func Mixed() error {
	err := Empty()
	err = Code(1)
	return err
}
func Alias(dst, src []byte) byte { dst[0] = 0; return src[0] }
`)
	write(filepath.Join(dir, "codec.goverify"), `package codec
func Shift(x int8, n uint64) (s int8, u byte, l byte) {}
func Wide() (s int8, u byte, l byte) { ensures s == -1 && u == 0 && l == 0 }
func Unsafe(x byte, n int) byte {}
func Missing() error {}
func Assumed() error { assumes Sentinel; ensures result != nil }
func Box() error { ensures result != nil }
func Empty() error { ensures result == nil }
func Ignore(err error) int {}
func Forward() (n int, err error) { ensures n == 1 && err != nil }
func Mixed() error {}
func Alias(dst, src []byte) byte {
    borrows write(dst)
    borrows read(src)
    requires len(dst) > 0 && len(src) > 0
    ensures result == old(src[0])
}
`)
	s := load(dir, "")
	expect(t, unsupported, "requires assumes Sentinel", func() { s.translate("Missing") })
	expect(t, unsupported, "unsupported value type error", func() { s.translate("Ignore") })
	expect(t, unsupported, "implicit error conversion", func() { s.translate("Mixed") })
	if manifest := s.translate("Assumed").manifest(); !strings.Contains(manifest, `"Sentinels"`) {
		t.Fatal("missing error assumption from manifest")
	}
	if !testing.Short() {
		t.Run("native nil", func(t *testing.T) {
			tr := testWorkers(t, "", dir, "Empty", false)
			if o := tr.try(nil); o.Kind != "ok" {
				t.Fatalf("nil error result: %+v", o)
			}
		})
	}
	c := fixtureChecker(t, s)
	negative := fixtureChecker(t, s)
	batch := newFixtureBatch(t)
	if batch != nil {
		c.lake = batch.lake
	}
	for _, name := range []string{"Shift", "Wide", "Unsafe", "Assumed", "Box", "Empty", "Forward", "Alias"} {
		t.Run(name, func(t *testing.T) {
			a := s.translate(name)
			s.generateFiles(a)
			if testing.Short() {
				return
			}
			if name == "Unsafe" {
				// Signed counts can be negative.
				expect(t, unproved, openCondition, func() { negative.proveSteps(a) })
				return
			}
			verify := func() {
				if name == "Assumed" {
					open := c.check(name)
					if len(open) != 1 || !strings.Contains(open[0], "Sentinel") {
						t.Fatalf("missing conditional result: %v", open)
					}
					return
				}
				expect(t, verified, "", checked(c, name))
			}
			if batch != nil {
				batch.check(t, c.prepare(name), verify)
			} else {
				verify()
			}
		})
	}
	if batch != nil {
		batch.lake.buildPending()
	}
}
