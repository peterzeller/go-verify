package lean

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// HeapModule names part i of the heap programs.
func HeapModule(i int) string {
	return "HeapProject" + strconv.Itoa(i)
}

// Heap renders the heap programs as independent modules that prove each
// of them faultless with GV.Heap.programSound, and a separate audit module
// that restates every claim and checks the axioms it depends on.
func Heap(progs []ir.HeapProgram, parts int) ([]string, string, error) {
	if parts > len(progs) {
		parts = len(progs)
	}
	var bs []*strings.Builder
	var a strings.Builder
	for i := range parts {
		b := &strings.Builder{}
		b.WriteString("import Heap\nopen GV.Heap\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 20000\n")
		bs = append(bs, b)
		fmt.Fprintf(&a, "import %s\n", HeapModule(i))
	}
	if len(bs) == 0 {
		return nil, "", fmt.Errorf("no heap modules")
	}
	a.WriteString("open GV.Heap\nset_option maxRecDepth 100000\n")
	var claims, proofs []string
	for n, p := range progs {
		b := guard.At(bs, n%len(bs))
		if len(p.Blocks) != len(p.Inv) || len(p.Blocks) == 0 {
			return nil, "", fmt.Errorf("heap program %s: %d blocks, %d invariants", p.Function, len(p.Blocks), len(p.Inv))
		}
		name := "heap" + strconv.Itoa(n)
		fmt.Fprintf(b, "\n-- %s\ndef %s : Prog := [", strings.ReplaceAll(p.Function, "\n", " "), name)
		for i, blk := range p.Blocks {
			if i != 0 {
				b.WriteString(",")
			}
			b.WriteString("\n  ⟨[")
			for j, x := range blk.Code {
				if j != 0 {
					b.WriteString(", ")
				}
				if err := heapInstr(b, x); err != nil {
					return nil, "", err
				}
			}
			b.WriteString("], ")
			if err := heapTerm(b, blk.Term); err != nil {
				return nil, "", err
			}
			b.WriteString("⟩")
		}
		fmt.Fprintf(b, "]\ndef %s_inv : List Know := [", name)
		for i, k := range p.Inv {
			if i != 0 {
				b.WriteString(",")
			}
			b.WriteString("\n  ")
			heapKnow(b, k)
		}
		var pre []string
		for _, r := range p.Pre {
			pre = append(pre, strconv.FormatUint(uint64(r), 10))
		}
		contract := fmt.Sprintf("[⟨%d, ⟨[%s], [], [], []⟩, none₀⟩]", p.Params, strings.Join(pre, ", "))
		fmt.Fprintf(b, "]\ntheorem %s_ok : Faultless [%s] %s :=\n  programSound (invs := [%s_inv]) (by decide)\n", name, name, contract, name)
		claims = append(claims, fmt.Sprintf("Faultless [%s] %s", name, contract))
		proofs = append(proofs, name+"_ok")
	}
	// One claim restates every program, so the audit walks the shared
	// model once.
	proof := strings.Join(proofs, ", ")
	if len(proofs) > 1 {
		proof = "⟨" + proof + "⟩"
	}
	fmt.Fprintf(&a, "theorem heapClaims :\n  %s :=\n  %s\n", strings.Join(claims, " ∧\n  "), proof)
	a.WriteString(`
open Lean in
run_cmd do
  let axioms ← collectAxioms ` + "``heapClaims" + `
  for ax in axioms do
    unless #[` + "``propext, ``Classical.choice, ``Quot.sound" + `].contains ax do
      throwError "disallowed proof dependency {ax}"
`)
	var out []string
	for _, b := range bs {
		out = append(out, b.String())
	}
	return out, a.String(), nil
}

func heapInstr(b *strings.Builder, x ir.HeapInstr) error {
	switch x.Op {
	case ir.HeapAlloc:
		fmt.Fprintf(b, ".alloc %d %d", x.Dst, x.Field)
	case ir.HeapLoad:
		fmt.Fprintf(b, ".load %d %d %d", x.Dst, x.Ptr, x.Field)
	case ir.HeapStore:
		fmt.Fprintf(b, ".store %d %d %d", x.Ptr, x.Field, x.Src)
	case ir.HeapHavoc:
		fmt.Fprintf(b, ".havoc %d", x.Dst)
	case ir.HeapDeref:
		fmt.Fprintf(b, ".deref %d", x.Ptr)
	case ir.HeapReadCall:
		fmt.Fprintf(b, ".readCall %d", x.Dst)
	case ir.HeapWriteCall:
		fmt.Fprintf(b, ".writeCall %d", x.Dst)
	case ir.HeapMove:
		fmt.Fprintf(b, ".move %d %d", x.Dst, x.Src)
	default:
		return fmt.Errorf("unknown heap instruction %d", x.Op)
	}
	return nil
}

func heapTerm(b *strings.Builder, t ir.HeapTerm) error {
	switch t.Kind {
	case ir.HeapGoto:
		fmt.Fprintf(b, ".goto %d", t.Yes)
	case ir.HeapBranch:
		fmt.Fprintf(b, ".branch %d %d %d", t.C, t.Yes, t.No)
	case ir.HeapReturn:
		b.WriteString(".ret 0")
	default:
		return fmt.Errorf("unknown heap terminator %d", t.Kind)
	}
	return nil
}

func heapKnow(b *strings.Builder, k ir.HeapKnow) {
	b.WriteString("⟨[")
	for i, r := range k.NonNil {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(b, "%d", r)
	}
	b.WriteString("]")
	for _, l := range [][]ir.HeapLoc{k.Read, k.Full, k.Filled} {
		b.WriteString(", [")
		for i, x := range l {
			if i != 0 {
				b.WriteString(", ")
			}
			fmt.Fprintf(b, "(%d, %d)", x.Reg, x.Field)
		}
		b.WriteString("]")
	}
	b.WriteString("⟩")
}
