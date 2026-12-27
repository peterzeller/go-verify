package main

import (
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestEverydayExamples(t *testing.T) { exampleProofs(t, "everyday") }

func TestConstantValues(t *testing.T) {
	for _, tc := range []struct{ name, body, want string }{
		{"imported", "import \"time\"\nfunc F() time.Duration { return 1 + time.Second }", "1000000001"},
		{"word size", "import \"strconv\"\nfunc F() int { return strconv.IntSize }", "64"},
		{"limits", "import \"math\"\nfunc F() int { return math.MaxInt - 1 }", "9223372036854775806"},
		{"iota", "const (\n\tA = iota * 3\n\tB\n\tC\n)\nfunc F() int { return C }", "6"},
		{"local", "func F() int { const k = 4; return k << 1 }", "8"},
		{"boolean", "const Debug = 1 < 2\nfunc F() bool { return !Debug }", "false"},
		{"array length", "func F() int { var a [3]int; return len(a) + 1 }", "4"},
		{"named string", "type T string\nconst A T = \"x\"\nfunc F() T { return A + \"y\" }", `"xy"`},
		{"dot import", "import . \"math/bits\"\nfunc F() int { return UintSize }", "64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result := typesPackage(t, tc.body).translate("F").program.Body
			for {
				b, ok := result.(ir.Block)
				if !ok {
					break
				}
				result = b.List[len(b.List)-1]
			}
			c, ok := result.(ir.Return).Result.Node.(ir.Const)
			if !ok || c.V.ExactString() != tc.want {
				t.Fatalf("got %v, want %s", c.V, tc.want)
			}
		})
	}
}

// A constant with another value on some platform can't stand for all of them.
func TestPlatformConstants(t *testing.T) {
	for _, tc := range []struct{ name, expr, extra string }{
		{"direct", "runtime.GOOS == \"linux\"", ""},
		{"through a constant", "k", "const k = len(runtime.GOARCH) > 3"},
		{"through another package", "os.O_CREATE == 64", ""},
		{"file name", "K == 1", ""},
		{"build tag", "Tagged == 1", ""},
		{"layout", "unsafe.Sizeof(0) == 8", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			write(filepath.Join(dir, "go.mod"), "module example.com/p\n\ngo 1.24\n")
			write(filepath.Join(dir, "p.go"), "package p\n\nimport (\n\t\"os\"\n\t\"runtime\"\n\t\"unsafe\"\n)\n\nvar _, _, _ = os.O_CREATE, runtime.GOOS, unsafe.Sizeof(0)\n"+tc.extra+"\nfunc F() bool { return "+tc.expr+" }\n")
			for _, goos := range []string{"linux", "darwin", "windows"} {
				write(filepath.Join(dir, "k_"+goos+".go"), "package p\n\nconst K = 1\n")
			}
			write(filepath.Join(dir, "tag.go"), "//go:build !plan9\n\npackage p\n\nconst Tagged = 1\n")
			s := load(dir, "")
			s.safety = true
			expect(t, unsupported, "may differ between platforms", func() { s.translate("F") })
		})
	}
}

func TestLiteralRejections(t *testing.T) {
	for _, tc := range []struct{ name, body, issue string }{
		{"long slice", "func F() []int { return []int{5000: 1} }", "slice literal of length 5001"},
		{"empty elements", "func F() []struct{} { return []struct{}{{}} }", "nonzero-sized"},
		{"order", "func F(xs []int) []int { return []int{xs[0], len(append(xs, 1))} }", ""},
		{"loop measure", "func F(n int) { for i := 0; i < n && len([]int{i}) > 0; i++ {} }", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := typesPackage(t, tc.body)
			if tc.issue == "" {
				defer func() {
					if recover() == nil {
						t.Fatal("expected a rejection")
					}
				}()
				s.translate("F")
				return
			}
			expect(t, unsupported, tc.issue, func() { s.translate("F") })
		})
	}
}

// The Go code itself satisfies the contracts, and a false one has a
// counterexample.
func TestEverydayWorkers(t *testing.T) {
	names := []string{"Timeout", "Escalate", "Fits", "NameOf", "Slots", "Primes", "Third", "Sparse", "Empty", "Pairs", "Pointers",
		"Max", "Rows", "Tail", "Fresh", "One", "Ages", "Swap", "Count", "Names", "Registry.Register", "Number", "Either", "Between", "Both", "Search"}
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			tr := testWorkers(t, "", fixture(t, "everyday"), name, false)
			g := property.NewGenerator(tr.adapter.Contract, 1)
			tested := 0
			for i := range 20 {
				o := tr.try(g.Next(i))
				if o.failed() || o.Kind == "invalid" {
					t.Fatalf("%+v", o)
				}
				if o.Kind == "ok" {
					tested++
				}
			}
			if tested == 0 {
				t.Fatal("no input satisfies the precondition")
			}
		})
	}
}

// Nearby false contracts and programs stay unproved.
func TestEverydayMutations(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean mutation tests")
	}
	for _, tc := range []struct{ name, file, from, to string }{
		{"Sparse", "literals.goverify", "seq[int]{9, 0, 0, 1}", "seq[int]{9, 0, 1, 0}"},
		{"Swap", "maps.goverify", "result[y] == x", "result[y] == y"},
		{"Either", "calls.go", "positive(a) || positive(b)", "positive(a) && positive(b)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, "everyday")
			edit(t, filepath.Join(dir, tc.file), tc.from, tc.to)
			expect(t, unproved, "", func() { run([]string{"prove", "--func", tc.name, dir}) })
		})
	}
}

// The Lean model and Go agree on new maps, literals and short-circuit calls.
func TestEverydayDifferential(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := fixture(t, "everyday")
	for _, name := range []string{"Swap", "Registry.Register", "Pointers", "Sparse", "Between"} {
		t.Run(name, func(t *testing.T) {
			log := projectOutput(t, verified, "test", "--differential", "--cases", "8", "--func", name, dir)
			containsAll(t, log, "comparison completed for 8 candidates (0 incomplete)")
		})
	}
}
