package main

import (
	"fmt"
	"math"
	"math/rand"
	"runtime"
	"strings"
	"testing"
)

// The float operations of the model give the bits that this machine gives.
func TestAnttFloats(t *testing.T) {
	needsAntt(t)
	if runtime.GOARCH != "amd64" {
		t.Skip("NaN results have other bits on this machine")
	}
	project := modelProject(t.TempDir())
	random := rand.New(rand.NewSource(1))
	check := func(width int, special []uint64, near func(uint64) uint64, run func(op string, x, y uint64) uint64) {
		var pairs [][2]uint64
		for _, x := range special {
			for _, y := range special {
				pairs = append(pairs, [2]uint64{x, y})
			}
		}
		for range 150 {
			x := random.Uint64() >> (64 - width)
			pairs = append(pairs, [2]uint64{x, random.Uint64() >> (64 - width)}, [2]uint64{x, near(x)})
		}
		var text strings.Builder
		var want []uint64
		text.WriteString("from Prim.Native.Nat use ℕ\nfrom std.Bool use Bool, cond\nfrom std.List use List, [], ◌∷◌\nfrom goverify.GV.World use bits\nuse goverify.GV.Floats as F\n\n" +
			"number : Bool → ℕ\nnumber b = cond b 1 0\n\nresults : ℕ → ℕ → List ℕ → List ℕ\nresults a b more =\n" +
			fmt.Sprintf("    let x = bits %d a in let y = bits %[1]d b in\n", width))
		var line []string
		for _, op := range []string{"add", "sub", "mul", "div"} {
			line = append(line, "(F.float_"+op+" x y).val")
		}
		for _, op := range []string{"eq", "lt", "le"} {
			line = append(line, "number (F.float_"+op+" x y)")
		}
		text.WriteString("    " + strings.Join(line, " ∷ ") + " ∷ (F.float_neg x).val ∷ more\n\nreply : List ℕ\nreply = ")
		for _, p := range pairs {
			fmt.Fprintf(&text, "results %d %d (", p[0], p[1])
			for _, op := range []string{"+", "-", "*", "/", "==", "<", "<=", "neg"} {
				want = append(want, run(op, p[0], p[1]))
			}
		}
		text.WriteString("[]" + strings.Repeat(")", len(pairs)) + "\n")
		name := fmt.Sprintf("floats%d", width)
		writeChanged(project.path("Generated", name), text.String())
		project.list()
		got, err := project.compute(t.Context(), project.path("Generated", name), "reply")
		if err != nil {
			t.Fatal(err)
		}
		if len(got) != len(want) {
			t.Fatalf("got %d results, want %d", len(got), len(want))
		}
		for i := range got {
			if got[i] != want[i] {
				t.Errorf("float%d: operation %d of %x: got %x, want %x", width, i%8, pairs[i/8], got[i], want[i])
			}
		}
	}
	truth := func(b bool) uint64 {
		if b {
			return 1
		}
		return 0
	}
	check(64, []uint64{0, 1 << 63, 1, 2, 3, 1<<52 - 1, 1 << 52, 1<<52 + 1, 1<<63 | 1<<52, math.Float64bits(1), math.Float64bits(-1), math.Float64bits(3),
		math.Float64bits(0.1), math.Float64bits(1 << 53), math.Float64bits(math.MaxFloat64), 1<<63 | math.Float64bits(math.MaxFloat64), 0x7ff << 52, 0xfff << 52, 0x7ff<<52 | 1, 0xfff<<52 | 1<<51 | 5},
		func(x uint64) uint64 { return x ^ 1<<63 ^ uint64(random.Intn(8)) },
		func(op string, a, b uint64) uint64 {
			x, y := math.Float64frombits(a), math.Float64frombits(b)
			switch op {
			case "+":
				return math.Float64bits(x + y)
			case "-":
				return math.Float64bits(x - y)
			case "*":
				return math.Float64bits(x * y)
			case "/":
				return math.Float64bits(x / y)
			case "==":
				return truth(x == y)
			case "<":
				return truth(x < y)
			case "<=":
				return truth(x <= y)
			}
			return math.Float64bits(-x)
		})
	check(32, []uint64{0, 1 << 31, 1, 2, 3, 1<<23 - 1, 1 << 23, 1<<23 + 1, 1<<31 | 1<<23, 0x3f800000, 0xbf800000, 0x40400000, 0x3dcccccd,
		0x4b800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7f800001, 0xffc00005},
		func(x uint64) uint64 { return x ^ 1<<31 ^ uint64(random.Intn(8)) },
		func(op string, a, b uint64) uint64 {
			x, y := math.Float32frombits(uint32(a)), math.Float32frombits(uint32(b))
			switch op {
			case "+":
				return uint64(math.Float32bits(x + y))
			case "-":
				return uint64(math.Float32bits(x - y))
			case "*":
				return uint64(math.Float32bits(x * y))
			case "/":
				return uint64(math.Float32bits(x / y))
			case "==":
				return truth(x == y)
			case "<":
				return truth(x < y)
			case "<=":
				return truth(x <= y)
			}
			return uint64(math.Float32bits(-x))
		})
}
