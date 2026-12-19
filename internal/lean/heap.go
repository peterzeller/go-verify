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

// Heap renders the heap programs as independent modules and a separate
// audit module that restates every claim and checks its axioms. Programs
// that call each other under contracts form one component, which
// GV.Heap.programSound proves faultless as a whole.
func Heap(progs []ir.HeapProgram, parts int) ([]string, string, error) {
	groups, err := heapComponents(progs)
	if err != nil {
		return nil, "", err
	}
	if parts > len(groups) {
		parts = len(groups)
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
	for n, group := range groups {
		b := guard.At(bs, n%len(bs))
		index := map[string]int{}
		for i, p := range group {
			index[p.Function] = i
		}
		name := "heap" + strconv.Itoa(n)
		var defs, invs, contracts []string
		for i, p := range group {
			def := name + "_" + strconv.Itoa(i)
			if err := heapProgram(b, def, p, index); err != nil {
				return nil, "", err
			}
			defs = append(defs, def)
			invs = append(invs, def+"_inv")
			var c strings.Builder
			fmt.Fprintf(&c, "⟨%d, ", p.Params)
			if err := heapKnow(&c, p.Pre); err != nil {
				return nil, "", err
			}
			c.WriteString(", none₀⟩")
			contracts = append(contracts, c.String())
		}
		claim := fmt.Sprintf("Faultless [%s] [%s]", strings.Join(defs, ", "), strings.Join(contracts, ", "))
		fmt.Fprintf(b, "theorem %s_ok : %s :=\n  programSound (invs := [%s]) (by decide)\n", name, claim, strings.Join(invs, ", "))
		claims = append(claims, claim)
		proofs = append(proofs, name+"_ok")
	}
	// The audit restates every claim, in chunks: one conjunction of
	// hundreds of claims overflows Lean's stack.
	var chunks, part, done []string
	for i, proof := range proofs {
		part = append(part, guard.At(claims, i))
		done = append(done, proof)
		if len(done) == heapChunk || i == len(proofs)-1 {
			name := "heapClaims" + strconv.Itoa(len(chunks))
			fmt.Fprintf(&a, "theorem %s :\n  %s :=\n  %s\n", name, strings.Join(part, " ∧\n  "), tuple(done))
			chunks = append(chunks, "``"+name)
			part, done = nil, nil
		}
	}
	fmt.Fprintf(&a, `
open Lean in
run_cmd do
  let mut axioms := #[]
  for c in #[%s] do
    axioms := axioms ++ (← collectAxioms c)
  for ax in axioms do`, strings.Join(chunks, ", "))
	a.WriteString(`
    unless #[` + "``propext, ``Classical.choice, ``Quot.sound" + `].contains ax do
      throwError "disallowed proof dependency {ax}"
`)
	var out []string
	for _, b := range bs {
		out = append(out, b.String())
	}
	return out, a.String(), nil
}

// heapChunk is the number of claims in one audit theorem.
const heapChunk = 32

// tuple proves a conjunction from proofs of its parts.
func tuple(proofs []string) string {
	if len(proofs) == 1 {
		return guard.At(proofs, 0)
	}
	return "⟨" + strings.Join(proofs, ", ") + "⟩"
}

// heapComponents groups the programs that call each other, keeping the
// order of their first member.
func heapComponents(progs []ir.HeapProgram) ([][]ir.HeapProgram, error) {
	at := map[string]int{}
	for i, p := range progs {
		if _, ok := at[p.Function]; ok {
			return nil, fmt.Errorf("heap program %s appears twice", p.Function)
		}
		at[p.Function] = i
	}
	root := make([]int, len(progs))
	for i := range root {
		root[i] = i
	}
	find := func(i int) int {
		for range len(root) {
			if i < 0 || i >= len(root) || root[i] == i {
				break
			}
			i = root[i]
		}
		return i
	}
	for i, p := range progs {
		for _, b := range p.Blocks {
			for _, x := range b.Code {
				if x.Op != ir.HeapCall {
					continue
				}
				j, ok := at[x.Target]
				if !ok {
					return nil, fmt.Errorf("heap program %s calls missing %s", p.Function, x.Target)
				}
				if ri, rj := find(i), find(j); ri != rj && rj >= 0 && rj < len(root) {
					root[rj] = ri
				}
			}
		}
	}
	group := map[int]int{}
	var out [][]ir.HeapProgram
	for i, p := range progs {
		r := find(i)
		g, ok := group[r]
		if !ok {
			g = len(out)
			group[r] = g
			out = append(out, nil)
		}
		if g >= 0 && g < len(out) {
			out[g] = append(out[g], p)
		}
	}
	return out, nil
}

func heapProgram(b *strings.Builder, def string, p ir.HeapProgram, index map[string]int) error {
	if len(p.Blocks) != len(p.Inv) || len(p.Blocks) == 0 {
		return fmt.Errorf("heap program %s: %d blocks, %d invariants", p.Function, len(p.Blocks), len(p.Inv))
	}
	fmt.Fprintf(b, "\n-- %s\ndef %s : Prog := [", strings.ReplaceAll(p.Function, "\n", " "), def)
	for i, blk := range p.Blocks {
		if i != 0 {
			b.WriteString(",")
		}
		b.WriteString("\n  ⟨[")
		for j, x := range blk.Code {
			if j != 0 {
				b.WriteString(", ")
			}
			if err := heapInstr(b, x, index); err != nil {
				return err
			}
		}
		b.WriteString("], ")
		if err := heapTerm(b, blk.Term); err != nil {
			return err
		}
		b.WriteString("⟩")
	}
	fmt.Fprintf(b, "]\ndef %s_inv : List Know := [", def)
	for i, k := range p.Inv {
		if i != 0 {
			b.WriteString(",")
		}
		b.WriteString("\n  ")
		if err := heapKnow(b, k); err != nil {
			return err
		}
	}
	b.WriteString("]\n")
	return nil
}

func heapInstr(b *strings.Builder, x ir.HeapInstr, index map[string]int) error {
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
	case ir.HeapCall:
		g, ok := index[x.Target]
		if !ok {
			return fmt.Errorf("heap call of missing %s", x.Target)
		}
		var args []string
		for _, a := range x.Args {
			args = append(args, strconv.FormatUint(uint64(a), 10))
		}
		fmt.Fprintf(b, ".call %d %d [%s]", x.Dst, g, strings.Join(args, ", "))
	case ir.HeapConst:
		fmt.Fprintf(b, ".const %d (%s)", x.Dst, heapInt(x.Num))
	case ir.HeapAddConst:
		fmt.Fprintf(b, ".addc %d %d (%s)", x.Dst, x.Ptr, heapInt(x.Num))
	case ir.HeapLen:
		fmt.Fprintf(b, ".len %d", x.Dst)
	case ir.HeapCompare:
		fmt.Fprintf(b, ".cmp %d %d %d %t", x.Dst, x.Ptr, x.Src, x.Strict)
	case ir.HeapBound:
		fmt.Fprintf(b, ".bound %d %d", x.Ptr, x.Src)
	case ir.HeapWithin:
		fmt.Fprintf(b, ".within %d %d", x.Ptr, x.Src)
	case ir.HeapAbove:
		fmt.Fprintf(b, ".above %d %d", x.Dst, x.Ptr)
	case ir.HeapDerive:
		b.WriteString(".derive ")
		if err := heapFact(b, x.Fact); err != nil {
			return err
		}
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
		fmt.Fprintf(b, ".ret %d", t.C)
	default:
		return fmt.Errorf("unknown heap terminator %d", t.Kind)
	}
	return nil
}

func heapKnow(b *strings.Builder, k ir.HeapKnow) error {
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
	b.WriteString(", [")
	for i, x := range k.Ints {
		if i != 0 {
			b.WriteString(", ")
		}
		if err := heapFact(b, x); err != nil {
			return err
		}
	}
	b.WriteString("]⟩")
	return nil
}

// heapInt spells a 64-bit integer as a Lean Int literal.
func heapInt(n int64) string {
	return strconv.FormatInt(n, 10)
}

func heapFact(b *strings.Builder, f ir.HeapFact) error {
	switch f.Kind {
	case ir.FactLE:
		fmt.Fprintf(b, "(.le %d %d (%s))", f.A, f.B, heapInt(f.C))
	case ir.FactLo:
		fmt.Fprintf(b, "(.lo %d (%s))", f.A, heapInt(f.C))
	case ir.FactHi:
		fmt.Fprintf(b, "(.hi %d (%s))", f.A, heapInt(f.C))
	case ir.FactTest:
		fmt.Fprintf(b, "(.test %d %d %d %t)", f.T, f.A, f.B, f.Strict)
	default:
		return fmt.Errorf("unknown heap fact %d", f.Kind)
	}
	return nil
}
