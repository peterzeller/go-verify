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
  (Ordered a decLen → Stop w a.src r.1 r.2 ∧
  (ValidHex w a.src → r = (a.src.size/2, none)))

-- Manual translation of Go 1.24.4 encoding/hex. Counters are naturals
-- with guards on arithmetic so verification must establish representability.
def slot (s : Buffer) (k : Nat) : Expr Loc := .guard (k < s.size) (s.at k)

def lookup (table : Bytes) (k : Byte) : Expr Byte := byteAt table k.toNat

def put (s : Buffer) (k : Nat) (x : Expr Byte) (next : Cmd α) : Cmd α :=
  .store (fun _ => slot s k) (fun _ => .bind x (fun y => .pure (Mem.enc y))) next

def encode : Program Args Nat where
  spec := encodeSpec
  body w a :=
    rangeLoop a.src.size 0
      (fun n j u => .test (j = 2*n ∧ Output w a (encAt w a) j u))
      (fun n j => .bind (fun u => read u a.src n) fun v =>
        put a.dst j (lookup alphabet (v >>> 4)) <|
        put a.dst (j+1) (lookup alphabet (v &&& 15)) <|
        .ret (fun _ => .guard (j+2 < wordLimit) (.step (j+2))))
      (fun _ => .ret (fun _ => .guard (a.src.size*2 < wordLimit) (a.src.size*2)))

abbrev Counters := Nat × Nat

def bad (i : Nat) (p : Byte) : Cmd (LoopResult Counters Result) :=
  .ret (fun _ => .pure (.returned (i, some (.invalid p))))

def pairStep (a : Args) (i j : Nat) : Cmd (LoopResult Counters Result) :=
  .bind (fun u => read u a.src (↑j - 1)) fun p =>
  .bind (fun u => read u a.src j) fun q =>
  .bind (fun _ => lookup reverseTable p) fun hi =>
  .bind (fun _ => lookup reverseTable q) fun lo =>
  .branch (fun _ => .pure (decide (hi.toNat > 15))) (bad i p) <|
  .branch (fun _ => .pure (decide (lo.toNat > 15))) (bad i q) <|
  put a.dst i (.pure ((hi <<< 4) ||| lo)) <|
  .ret (fun _ => .guard (i+1 < wordLimit ∧ j+2 < wordLimit) (.step (i+1,j+2)))

def finish (a : Args) (i j : Nat) : Cmd Result :=
  .branch (fun _ => .pure (decide (a.src.size % 2 = 1)))
    (.bind (fun u => read u a.src (↑j - 1)) fun p =>
     .bind (fun _ => lookup reverseTable p) fun hi =>
     .branch (fun _ => .pure (decide (hi.toNat > 15)))
       (.ret (fun _ => .pure (i, some (.invalid p))))
       (.ret (fun _ => .pure (i, some .length))))
    (.ret (fun _ => .pure (i, none)))

def decode : Program Args Result where
  spec := decodeSpec
  body w a :=
    .loop 0 ((0,1) : Counters)
      (fun _ ij _ => .pure (decide (ij.2 < a.src.size)))
      (fun _ ij u => .test (ij.2 = 2*ij.1+1 ∧ 2*ij.1 ≤ a.src.size ∧
        Output w a (decAt w a) ij.1 u))
      (fun _ ij _ => .pure ((a.src.size : Int) - 2*ij.1))
      (fun _ ij => pairStep a ij.1 ij.2)
      (fun ij => finish a ij.1 ij.2)

end HexProof
