import Proof.HexSpec

namespace HexProof
open GV GV.Mem

structure Args where
  dst : Buffer
  src : Buffer

def region (s : Buffer) (n : Nat) (l : Loc) : Prop := ∃ k, k < n ∧ s.at k = l

-- Before reading src[k], the loop has written need(k) bytes. Those
-- stores must miss this byte for functional correctness. Safety needs
-- only a sufficiently long destination, even with arbitrary overlap.
def Ordered (a : Args) (need : Nat → Nat) : Prop :=
  ∀ k, k < a.src.size → ∀ i, i < need k → a.dst.at i ≠ a.src.at k

def encLen (n : Nat) := n*2
def decLen (n : Nat) := n/2

theorem inPlace (a : Args) (start : a.dst.at 0 = a.src.at 0) : Ordered a decLen := by
  intro k _ i hi
  simp only [Slice.at, Nat.add_zero, Prod.mk.injEq] at start
  simp only [Slice.at, start.2, ne_eq, Prod.mk.injEq]
  unfold decLen at hi
  omega

def encAt (w : World) (a : Args) (k : Nat) (b : Byte) :=
  Ordered a encLen → Encodes w a.src k b

def decAt (w : World) (a : Args) (k : Nat) (b : Byte) :=
  Ordered a decLen → Decodes w a.src k b

-- Exactly the first n bytes have been produced. Everything else in dst,
-- including the unfilled suffix after an error, retains its entry value.
def Output (w : World) (a : Args) (rel : Nat → Byte → Prop) (n : Nat) (u : World) :=
  (∀ k, k < n → rel k (get u a.dst k)) ∧
  (∀ k, n ≤ k → k < a.dst.size → u.heap (a.dst.at k) = w.heap (a.dst.at k))

def contract (need : Nat → Nat) (post : World → Args → α → World → Prop) : Contract Args α where
  reads _ a := region a.src a.src.size
  writes _ a := region a.dst (need a.src.size)
  pre _ a := .test (need a.src.size ≤ a.dst.size)
  post w a r u := .test (post w a r u)

def encodeSpec := contract encLen fun w a n u =>
  n = a.src.size*2 ∧ Output w a (encAt w a) n u

def decodeSpec : Contract Args Result := contract decLen fun w a r u =>
  Output w a (decAt w a) r.1 u ∧ r.1 ≤ a.src.size/2 ∧
  (r.2 = none → r.1 = a.src.size/2) ∧
  (Ordered a decLen → Stop w a.src r.1 r.2 ∧
  (ValidHex w a.src → r = (a.src.size/2, none)))

abbrev GoError := Option (String × Nat)
abbrev GoResult := Word × GoError × Unit

def packError : Option Error → GoError
  | none => none
  | some .length => some ("ErrLength", 0)
  | some (.invalid p) => some ("InvalidByteError", p.toNat)

def pack (r : Result) : GoResult := (word r.1, packError r.2, ())

abbrev Inputs := Buffer × Buffer × Unit

def Args.inputs (a : Args) : Inputs := (a.dst, a.src, ())

-- Strengthen the postcondition without changing the translated commands.
def strengthened (p : Program Inputs α) (c : Contract Args β) (box : β → α) :
    Program Args α where
  spec := {
    reads := c.reads
    writes := c.writes
    pre := c.pre
    post := fun w a x u => .test (∃ r, x = box r ∧ claim (c.post w a r u))}
  body w a := p.body w a.inputs
  deps := p.deps

end HexProof
