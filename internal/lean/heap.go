package lean

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Heap renders the heap programs as a module that proves each of them
// faultless with GV.Heap.programSound, and a separate audit module that
// restates every claim and checks the axioms it depends on.
func Heap(progs []ir.HeapProgram) (string, string, error) {
	var b, a strings.Builder
	b.WriteString("import Heap\nopen GV.Heap\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 20000\n")
	a.WriteString("import HeapProject\nopen GV.Heap\n")
	var claims []string
	for n, p := range progs {
		if len(p.Blocks) != len(p.Inv) || len(p.Blocks) == 0 {
			return "", "", fmt.Errorf("heap program %s: %d blocks, %d invariants", p.Function, len(p.Blocks), len(p.Inv))
		}
		name := "heap" + strconv.Itoa(n)
		fmt.Fprintf(&b, "\n-- %s\ndef %s : Prog := [", strings.ReplaceAll(p.Function, "\n", " "), name)
		for i, blk := range p.Blocks {
			if i != 0 {
				b.WriteString(",")
			}
			b.WriteString("\n  ⟨[")
			for j, x := range blk.Code {
				if j != 0 {
					b.WriteString(", ")
				}
				if err := heapInstr(&b, x); err != nil {
					return "", "", err
				}
			}
			b.WriteString("], ")
			if err := heapTerm(&b, blk.Term); err != nil {
				return "", "", err
			}
			b.WriteString("⟩")
		}
		fmt.Fprintf(&b, "]\ndef %s_inv : List Know := [", name)
		for i, k := range p.Inv {
			if i != 0 {
				b.WriteString(",")
			}
			b.WriteString("\n  ")
			heapKnow(&b, k)
		}
		contract := "[⟨0, none₀, none₀⟩]"
		fmt.Fprintf(&b, "]\ntheorem %s_ok : Faultless [%s] %s :=\n  programSound (invs := [%s_inv]) (by decide)\n", name, name, contract, name)
		fmt.Fprintf(&a, "theorem %s_claim : Faultless [%s] %s := %s_ok\n", name, name, contract, name)
		claims = append(claims, "``"+name+"_claim")
	}
	fmt.Fprintf(&a, `
open Lean in
run_cmd do
  for claim in [%s] do
    let axioms ← collectAxioms claim
    for ax in axioms do
      unless #[`+"``propext, ``Classical.choice, ``Quot.sound"+`].contains ax do
        throwError "disallowed proof dependency {ax}"
`, strings.Join(claims, ", "))
	return b.String(), a.String(), nil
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
