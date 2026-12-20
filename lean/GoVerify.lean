import Lean

namespace GV
abbrev Word := BitVec 64
-- Exclusive upper bound on nonnegative Go int values.
scoped notation "wordLimit" => 9223372036854775808
abbrev Loc := Nat × Nat

-- A common denominator per location represents any finite family of
-- rational shares exactly. Resource composition adds numerators.
structure Ledger where
  capacity : Loc → Nat
  positive : ∀ l, 0 < capacity l
  value : Loc → Word

abbrev Shares := Loc → Nat
def Valid (l : Ledger) (p : Shares) := ∀ a, p a ≤ l.capacity a
def Join (l : Ledger) (p q r : Shares) :=
  Valid l r ∧ ∀ a, p a + q a = r a

theorem split {l : Ledger} {p q : Shares} (v : Valid l p) (h : ∀ a, q a ≤ p a) :
    Join l q (fun a => p a - q a) p :=
  ⟨v, fun a => Nat.add_sub_of_le (h a)⟩

theorem recombine {l : Ledger} {p q r : Shares} (h : Join l p q r) :
    Valid l (fun a => p a + q a) ∧ (fun a => p a + q a) = r := by
  obtain ⟨hValid, hSum⟩ := h
  have hTotal : (fun a => p a + q a) = r := funext hSum
  exact ⟨by simpa only [hTotal] using hValid, hTotal⟩

theorem noDoubleWrite {l : Ledger} {p q r : Shares} (h : Join l p q r)
    (a : Loc) (readable : 0 < p a) : q a < l.capacity a := by
  obtain ⟨hCapacity, hSum⟩ := h
  calc
    q a < p a + q a    := Nat.lt_add_of_pos_left readable
    _   = r a          := hSum a
    _   ≤ l.capacity a := hCapacity a

def word (n : Nat) : Word := BitVec.ofNat 64 n

theorem signed_word {n : Nat} (h : n < wordLimit) : (word n).toInt = (n : Int) := by
  calc
    (word n).toInt = (n : Int).bmod (2 ^ 64) := BitVec.toInt_ofNat n
    _              = n := Int.bmod_eq_of_le (by omega) (by omega)

theorem signed_inc {x : Word} (h : x.toInt < 9223372036854775807) :
    (x + 1).toInt = x.toInt + 1 := by
  have hLower : -wordLimit ≤ x.toInt := BitVec.le_toInt x
  calc
    (x + 1).toInt = (x.toInt + (1#64).toInt).bmod (2 ^ 64) := BitVec.toInt_add x 1
    _             = (x.toInt + 1).bmod (2 ^ 64) := by rw [BitVec.toInt_one (by decide)]
    _             = x.toInt + 1 := Int.bmod_eq_of_le (by omega) (by omega)

-- Recover the index from the guard and invariant. Proofs using this lemma
-- do not need the translator's numeric store slots or word modulus.
theorem index_step {n : Nat} {i : Int} (fits : n < wordLimit)
    (lo : 1 ≤ i) (guard : i < ↑n) :
    i.toNat < n ∧
    (i + 1).bmod 18446744073709551616 = i + 1 ∧
    (i + 1).toNat = i.toNat + 1 ∧
    (0 ≤ i + 1 ∧ i + 1 ≤ ↑n) := by
  have hIndex : i.toNat < n := by omega
  have hNoWrap : (i + 1).bmod 18446744073709551616 = i + 1 :=
    Int.bmod_eq_of_le (by omega) (by omega)
  have hNext : (i + 1).toNat = i.toNat + 1 := by omega
  have hBounds : 0 ≤ i + 1 ∧ i + 1 ≤ ↑n := by omega
  exact ⟨hIndex, hNoWrap, hNext, hBounds⟩

@[simp] theorem word_zero : word 0 = 0 := rfl
@[simp] theorem word_one : word 1 = 1 := rfl

-- All functions and contracts use the same typed expression language.
-- Even a partial operation has a mathematical value. The machine is
-- allowed to use that value only after establishing safe.
inductive Expr : Type → Type 1 where
  | pure {α : Type} (x : α) : Expr α
  | guard {α : Type} (ok : Prop) [Decidable ok] (x : α) : Expr α
  | bind {α β : Type} (e : Expr α) (k : α → Expr β) : Expr β
  | branch {α : Type} (b : Bool) (yes no : Expr α) : Expr α
  | bounded (all : Bool) (n : Nat) (body : Nat → Expr Bool) : Expr Bool
  | quant {α : Type} (all : Bool) (dom : α → Prop) (body : α → Expr Bool) : Expr Bool
  | test (p : Prop) : Expr Bool
  -- Concrete execution may pause to ask the host for a growth choice.
  | growth (layout need choice : Nat) : Expr Unit

open scoped Classical in
noncomputable def eval {α : Type} : Expr α → α
  | .growth .. => ()
  | .pure x | @Expr.guard _ _ _ x => x
  | .bind e k => eval (k (eval e))
  | .branch b yes no => if b then eval yes else eval no
  | .test p => decide p
  | .bounded all n body =>
    if all then decide (∀ i, i < n → eval (body i) = true)
    else decide (∃ i, i < n ∧ eval (body i) = true)
  | .quant all dom body =>
    if all then decide (∀ x, dom x → eval (body x) = true)
    else decide (∃ x, dom x ∧ eval (body x) = true)

def safe {α : Type} : Expr α → Prop
  | .pure _ | .test _ | .growth .. => True
  | @Expr.guard _ ok _ _ => ok
  | .bind e k => safe e ∧ safe (k (eval e))
  | .branch b yes no => (b = true → safe yes) ∧ (b = false → safe no)
  | .bounded _ n body => ∀ i, i < n → safe (body i)
  | .quant _ dom body => ∀ x, dom x → safe (body x)

def claim (e : Expr Bool) := safe e ∧ eval e = true

-- Permissions are immutable. Updating the unique writable root returns a
-- new snapshot with the same allocation identity and ledger. Reads and
-- writes use backing locations, including offsets for subslices.
structure World where
  ledger : Ledger
  own : Shares
  -- A runtime chooses a capacity for each element layout and requested length.
  growth : Nat → Nat → Nat

def World.full (w : World) (loc : Loc) :=
  0 < w.own loc ∧ w.own loc = w.ledger.capacity loc

instance (w : World) (l : Loc) : Decidable (w.full l) := by unfold World.full; infer_instance

structure Ref (α : Type) where
  id : Nat
  nil : Bool
  contents : α

-- Zero-valued fields of a Go struct start with nil descriptors. Contents
-- of a nil pointer are placeholders, inaccessible via the dereference rule.
instance [Inhabited α] : Inhabited (Ref α) := ⟨⟨0, true, default⟩⟩

def Ref.borrow (w : World) (p : Ref α) := p.nil = true ∨ 0 < w.own (p.id,0)
def Ref.writable (w : World) (p : Ref α) := p.nil = true ∨ w.full (p.id,0)

def deref (w : World) (p : Ref α) : Expr α :=
  .guard (p.nil = false ∧ 0 < w.own (p.id,0)) p.contents

def setRef (w : World) (p : Ref α) (x : α) : Expr (Ref α) :=
  .guard (p.nil = false ∧ w.full (p.id,0)) {p with contents := x}

structure Slice (α : Type) where
  backing : List α
  id : Nat
  offset : Nat
  size : Nat
  capacity : Nat
  nil : Bool
  fresh : Bool
  fits : size ≤ capacity ∧ offset + capacity ≤ backing.length ∧
    capacity < wordLimit ∧ (nil = true → capacity = 0)

instance : Inhabited (Slice α) := ⟨⟨[], 0, 0, 0, 0, true, false, by simp⟩⟩

-- Local storage has its own namespace. All of its slots are exclusively
-- held. A reslice preserves this distinction, including an empty view.
def World.forSlice (w : World) (fresh : Bool) : World :=
  if fresh then { w with own := w.ledger.capacity } else w

@[simp] theorem World.localOwn (w : World) (l : Loc) :
    (w.forSlice true).own l = w.ledger.capacity l := rfl

@[simp] theorem World.accessLedger (w : World) (fresh : Bool) :
    (w.forSlice fresh).ledger = w.ledger := by cases fresh <;> rfl

def Slice.borrow (w : World) (s : Slice α) :=
  ∀ i, i < s.size → 0 < (w.forSlice s.fresh).own (s.id, s.offset + i)

def Slice.writable (w : World) (s : Slice α) :=
  ∀ i, i < s.size → (w.forSlice s.fresh).full (s.id, s.offset + i)

@[simp] theorem size_signed (s : Slice α) : (word s.size).toInt = ↑s.size :=
  signed_word (Nat.lt_of_le_of_lt s.fits.1 s.fits.2.2.1)

@[simp] theorem capacity_signed (s : Slice α) : (word s.capacity).toInt = ↑s.capacity :=
  signed_word s.fits.2.2.1

def read [Inhabited α] (w : World) (s : Slice α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ 0 < (w.forSlice s.fresh).own (s.id,s.offset + i.toNat))
    (s.backing.getD (s.offset + i.toNat) default)

def setSlice (w : World) (s : Slice α) (i : Int) (x : α) : Expr (Slice α) :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ (w.forSlice s.fresh).full (s.id,s.offset + i.toNat))
    {s with backing := s.backing.set (s.offset + i.toNat) x, fits := by simpa using s.fits}

def subslice (s : Slice α) (lo hi : Int) : Expr (Slice α) :=
  if h : 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity then
    .pure ⟨s.backing, s.id, s.offset + lo.toNat, hi.toNat - lo.toNat,
      s.capacity - lo.toNat, s.nil, s.fresh, by
        obtain ⟨_, hBacking, hLimit, hNil⟩ := s.fits
        have hSize : hi.toNat - lo.toNat ≤ s.capacity - lo.toNat := by omega
        have hEnd : s.offset + lo.toNat + (s.capacity - lo.toNat) ≤ s.backing.length := by
          omega
        have hCapacity : s.capacity - lo.toNat < wordLimit := by omega
        have hEmpty : s.nil = true → s.capacity - lo.toNat = 0 := by
          intro h
          simp [hNil h]
        exact ⟨hSize, hEnd, hCapacity, hEmpty⟩⟩
  else .guard False s

-- Slice permissions are predicates on the same ledger, even when views
-- overlap. Forming a view checks its bounds without reading its contents.
def Slice.readRegion (w : World) (s : Slice α) (lo hi : Int) :=
  ∀ i, lo.toNat ≤ i → i < hi.toNat → 0 < (w.forSlice s.fresh).own (s.id, s.offset + i)

def Slice.writeRegion (w : World) (s : Slice α) (lo hi : Int) :=
  ∀ i, lo.toNat ≤ i → i < hi.toNat → (w.forSlice s.fresh).full (s.id, s.offset + i)

def checkRegion (s : Slice α) (lo hi : Int) : Expr Bool :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity) true

-- Keep the descriptor saved at declaration, using the current backing
-- of the writable parameter. Writes through an alias use this in reverse.
def rebase (view storage : Slice α) : Expr (Slice α) :=
  if h : view.id = storage.id ∧ view.fresh = storage.fresh ∧
      view.offset + view.capacity ≤ storage.backing.length then
    .pure { view with backing := storage.backing, fits := ⟨view.fits.1, h.2.2, view.fits.2.2⟩ }
  else .guard False view

-- The translator supplies a conservative element count for a 1 GiB
-- allocation. Resource exhaustion is outside the execution model.
def makeSlice (site limit : Nat) (zero : α) (n c : Int) : Expr (Slice α) :=
  if h : 0 ≤ n ∧ n ≤ c ∧ c.toNat ≤ limit ∧ c.toNat < wordLimit then
    .pure ⟨List.replicate c.toNat zero, site, 0, n.toNat, c.toNat, false, true,
      by simp; omega⟩
  else .guard False default

-- The old Go descriptor remains visible to the caller. Only reuse changes
-- its backing, at precisely the slot after the visible prefix.
def Slice.afterAppend (s : Slice α) (x : α) : Slice α :=
  { s with
    backing := if s.size < s.capacity then s.backing.set (s.offset + s.size) x else s.backing
    fits := by split <;> simpa using s.fits }

def Slice.push (w : World) (layout : Nat) (zero : α) (s : Slice α) (x : α) : Slice α :=
  if h : s.size < s.capacity then
    { s.afterAppend x with
      size := s.size + 1, nil := false
      fits := by
        have hFits := (s.afterAppend x).fits
        exact ⟨h, hFits.2.1, hFits.2.2.1, by simp⟩ }
  else if h : s.size + 1 < wordLimit then
    let n := s.size + 1
    let cap := min (wordLimit - 1) (max n (w.growth layout n))
    let values := (s.backing.drop s.offset).take s.size
    have hLength : values.length = s.size := by
      have hFits := s.fits
      simp [values, Nat.min_eq_left (show s.size ≤ s.backing.length - s.offset by omega)]
    have hCapacity : n ≤ cap ∧ cap < wordLimit := by unfold cap n; omega
    ⟨values ++ x :: List.replicate (cap - n) zero, s.id + 1, 0, n, cap, false, true,
      by simp [hLength]; unfold n at *; omega⟩
  else s

def appendOne (w : World) (layout limit : Nat) (zero : α) (s : Slice α) (x : α) :
    Expr (Slice α) :=
  .bind (.guard ((∀ i, i < s.size → 0 < (w.forSlice s.fresh).own (s.id, s.offset + i)) ∧
    (s.size < s.capacity → (w.forSlice s.fresh).full (s.id, s.offset + s.size)) ∧
    (s.capacity ≤ s.size → s.size + 1 ≤ limit) ∧ s.size + 1 < wordLimit)
    ()) fun _ =>
    let need := if s.size < s.capacity then 0 else s.size + 1
    .bind (.growth layout need (w.growth layout need)) fun _ =>
      .pure (s.push w layout zero x)

namespace Slice

variable {α : Type} {s : Slice α} {x zero : α} {w : World} {layout i : Nat}

theorem pushSize (h : s.size + 1 < wordLimit) :
    (s.push w layout zero x).size = s.size + 1 := by
  by_cases hRoom : s.size < s.capacity <;> simp [push, hRoom, h]

theorem pushNil (h : s.size + 1 < wordLimit) :
    (s.push w layout zero x).nil = false := by
  by_cases hRoom : s.size < s.capacity <;> simp [push, hRoom, h]

theorem pushCapacity (room : s.size < s.capacity) :
    (s.push w layout zero x).capacity = s.capacity := by
  simp [push, room, afterAppend]

theorem pushFresh (h : s.size + 1 < wordLimit) :
    (s.push w layout zero x).fresh = (if s.size < s.capacity then s.fresh else true) := by
  by_cases hRoom : s.size < s.capacity <;> simp [push, hRoom, h, afterAppend]

theorem pushRead (h : s.size + 1 < wordLimit) :
    let r := s.push w layout zero x
    0 < (w.forSlice r.fresh).own (r.id, r.offset + i) ↔
      (s.size < s.capacity → 0 < (w.forSlice s.fresh).own (s.id, s.offset + i)) := by
  by_cases hRoom : s.size < s.capacity <;>
    simp [push, hRoom, h, afterAppend, Ledger.positive]

-- The new last element and the old prefix agree on both allocation paths.
theorem pushIndex (h : s.size + 1 < wordLimit) (hi : i ≤ s.size) :
    let r := s.push w layout zero x
    r.backing[r.offset + i]? =
      if i = s.size then some x else s.backing[s.offset + i]? := by
  have hFits := s.fits
  by_cases hRoom : s.size < s.capacity
  · have hSlot : s.offset + s.size < s.backing.length := by omega
    simp [push, hRoom, afterAppend, List.getElem?_set, hSlot, eq_comm]
  · have hLength : ((s.backing.drop s.offset).take s.size).length = s.size := by
      simp [Nat.min_eq_left (show s.size ≤ s.backing.length - s.offset by omega)]
    by_cases hLast : i = s.size
    · have hEnd : ((s.backing.drop s.offset).take s.size).length ≤ i := by omega
      simp only [push, dif_neg hRoom, dif_pos h, Nat.zero_add, List.getElem?_append_right hEnd]
      simp [hLength, hLast]
    · have hIndex : i < s.size := by omega
      have hBefore : i < ((s.backing.drop s.offset).take s.size).length := by omega
      simp only [push, dif_neg hRoom, dif_pos h, Nat.zero_add, List.getElem?_append_left hBefore,
        List.getElem?_take_of_lt hIndex, List.getElem?_drop, if_neg hLast]

end Slice


-- A map has a single read capability. Nil maps have no entries. Keys in
-- this fragment have reflexive equality (integer, byte string or bool).
structure Dict (κ α : Type) where
  entries : List (κ × α)
  id : Nat
  nil : Bool
  empty : nil = true → entries = []

instance : Inhabited (Dict κ α) := ⟨⟨[], 0, true, by simp⟩⟩

def Dict.borrow (w : World) (m : Dict κ α) := m.nil = true ∨ 0 < w.own (m.id,0)

def Dict.writable (w : World) (m : Dict κ α) := m.nil = true ∨ w.full (m.id,0)

instance (w : World) (m : Dict κ α) : Decidable (Dict.borrow w m) := by
  unfold Dict.borrow
  infer_instance

-- The first matching entry wins. Inserting a key replaces all old bindings
-- for it and preserves every other key. We quantify over all lists, which
-- include every finite Go map with one entry per key.
def setMap [BEq κ] (w : World) (m : Dict κ α) (key : κ) (x : α) : Expr (Dict κ α) :=
  .guard (m.nil = false ∧ w.full (m.id,0))
    ⟨(key,x) :: m.entries.filter (fun p => !(p.1 == key)), m.id, false, by simp⟩

def lookup [BEq κ] (w : World) (m : Dict κ α) (key : κ) (zero : α) : Expr (α × Bool) :=
  .guard (Dict.borrow w m) (match m.entries.find? (fun p => p.1 == key) with
    | some p => (p.2, true)
    | none => (zero, false))

abbrev Bytes := List (BitVec 8)
def concat (a b : Bytes) : Expr Bytes :=
  .guard (a.length + b.length < wordLimit) (a ++ b)

def byteAt (s : Bytes) (i : Int) : Expr (BitVec 8) :=
  .guard (0 ≤ i ∧ i.toNat < s.length) (s.getD i.toNat 0)
def byteSlice (s : Bytes) (lo hi : Int) : Expr Bytes :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.length)
    ((s.take hi.toNat).drop lo.toNat)

def lift1 (f : α → β) (a : Expr α) : Expr β :=
  .bind a (fun x => .pure (f x))
def lift2 (f : α → β → γ) (a : Expr α) (b : Expr β) : Expr γ :=
  .bind a (fun x => .bind b (fun y => .pure (f x y)))
def both (a b : Expr Bool) : Expr Bool :=
  .bind a (fun x => .branch x b (.pure false))
def either (a b : Expr Bool) : Expr Bool :=
  .bind a (fun x => .branch x (.pure true) b)

-- Simplify short-circuit conditions directly. Expanding nested binds and
-- branches first duplicates their left operands throughout safety goals.
theorem safe_both (a b : Expr Bool) :
    safe (both a b) ↔ safe a ∧ (eval a = true → safe b) := by
  simp [both, safe]

theorem safe_either (a b : Expr Bool) :
    safe (either a b) ↔ safe a ∧ (eval a = false → safe b) := by
  simp [either, safe]

theorem eval_both (a b : Expr Bool) : eval (both a b) = (eval a && eval b) := by
  cases h : eval a <;> simp [both, eval, h]

theorem eval_either (a b : Expr Bool) : eval (either a b) = (eval a || eval b) := by
  cases h : eval a <;> simp [either, eval, h]

theorem claim_both (a b : Expr Bool) :
    claim (both a b) ↔ claim a ∧ claim b := by
  simp only [claim, safe_both, eval_both, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨ha, hb⟩, hLeft, hRight⟩
    exact ⟨⟨ha, hLeft⟩, hb hLeft, hRight⟩
  · rintro ⟨⟨ha, hLeft⟩, hb, hRight⟩
    exact ⟨⟨ha, fun _ => hb⟩, hLeft, hRight⟩

def Slice.get [Inhabited α] (s : Slice α) (i : Nat) :=
  s.backing.getD (s.offset + i) default

-- Element quantification and index quantification both traverse positions.
-- A logical prefix only observes the visible slice, never spare capacity.
def elements [Inhabited α] (w : World) (all : Bool) (s : Slice α) (n : Int)
    (body : α → Expr Bool) : Expr Bool :=
  .bind (.guard (0 ≤ n ∧ n.toNat ≤ s.size ∧
    ∀ i, i < n.toNat → 0 < (w.forSlice s.fresh).own (s.id, s.offset + i)) ()) fun _ =>
    .bounded all n.toNat (fun i => body (s.get i))

def indices (all : Bool) (s : Slice α) (n : Int) (body : Word → Expr Bool) : Expr Bool :=
  .bind (.guard (0 ≤ n ∧ n.toNat ≤ s.size) ()) fun _ =>
    .bounded all n.toNat (fun i => body (word i))

def allPred (α : Type) (body : (α → Prop) → Expr Bool) : Expr Bool :=
  .quant true (fun _ => True) body

def maxWord (x y : BitVec n) := if x.toInt < y.toInt then y else x

-- Writes preserve the identity and shape of a borrowed view.
def Slice.sameView (a b : Slice α) :=
  b.size = a.size ∧ b.id = a.id ∧ b.offset = a.offset ∧ b.capacity = a.capacity ∧ b.nil = a.nil ∧ b.fresh = a.fresh
def Dict.sameView (a b : Dict κ α) := b.id = a.id ∧ b.nil = a.nil
def Ref.sameView (a b : Ref α) := b.id = a.id ∧ b.nil = a.nil

instance (a b : Slice α) : Decidable (a.sameView b) := by unfold Slice.sameView; infer_instance
instance (a b : Dict κ α) : Decidable (a.sameView b) := by unfold Dict.sameView; infer_instance
instance (a b : Ref α) : Decidable (a.sameView b) := by unfold Ref.sameView; infer_instance

structure Contract (A B : Type) where
  borrow : World → A → Prop
  pre : World → A → Expr Bool
  post : World → A → B → Expr Bool

-- Each direct call has a typed interpretation. None includes divergence,
-- panics and failed accesses. The driver checks every dependency separately.
abbrev Calls := (A B : Type) → Nat → A → Option B

def Meets (w : World) (o : Calls) (id : Nat) (c : Contract A B) :=
  ∀ a, c.borrow w a → claim (c.pre w a) →
    ∃ r, o A B id a = some r ∧ claim (c.post w a r)

-- A break supplies the current state to the exit continuation. Only
-- another iteration crosses the back edge and needs a smaller measure.
inductive LoopResult (σ α : Type) where
  | step (state : σ)
  | stop (state : σ)
  | returned (value : α)

-- Annotations are ignored by the execution rules.
inductive Cmd : Type → Type 1 where
  -- No Finishes constructor can execute a site marked unreachable.
  | reject {α} : Cmd α
  | ret {α} (e : Expr α) : Cmd α
  | bind {σ α} (e : Expr σ) (k : σ → Cmd α) : Cmd α
  | branch {α} (e : Expr Bool) (yes no : Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : Expr A) (k : B → Cmd α) : Cmd α
  | loop {σ α} (n : Nat) (s : σ) (test inv : Nat → σ → Expr Bool)
      (measure : Nat → σ → Expr Int) (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : Cmd α

-- Capture the initial length once. The hidden counter is a natural number
-- independent of any assignments to the Go range variables.
def rangeLoop (size : Nat) (s : σ) (inv : Nat → σ → Expr Bool)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : Cmd α :=
  .loop 0 s (fun n _ => .pure (decide (n < size)))
    (fun n x => both (.pure (decide (n ≤ size))) (inv n x))
    (fun n _ => .pure ((size : Int) - n)) body exit

structure Program (A B : Type) where
  spec : Contract A B
  body : World → A → Cmd B
  deps : World → Calls → Prop := fun _ _ => True

-- Typed continuation stack. Every constructor of Finishes accounts for
-- a single control step. The final frame checks the caller's postcondition.
inductive Stack : Type → Type 1 where
  | halt {α} (post : α → Prop) : Stack α
  | push {α β} (resume : α → Cmd β) (rest : Stack β) : Stack α

def resume (n : Nat) (test inv : Nat → σ → Expr Bool) (m : Nat → σ → Expr Int)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : LoopResult σ α → Cmd α
  | .step s => .loop (n+1) s test inv m body exit
  | .stop s => exit s
  | .returned a => .ret (.pure a)

inductive Finishes (o : Calls) : {α : Type} → Cmd α → Stack α → Prop where
  | done : safe e → post (eval e) → Finishes o (.ret e) (.halt post)
  | pop : safe e → Finishes o (k (eval e)) rest → Finishes o (.ret e) (.push k rest)
  | bind : safe e → Finishes o (k (eval e)) rest → Finishes o (.bind e k) rest
  | yes : claim e → Finishes o y k → Finishes o (.branch e y n) k
  | no : safe e → eval e = false → Finishes o n k → Finishes o (.branch e y n) k
  | call : safe a → o _ _ callee (eval a) = some r → Finishes o (next r) k →
      Finishes o (.call callee c a next) k
  | enter : claim (t n s) →
      Finishes o (b n s) (.push (resume n t i m b exit) k) →
      Finishes o (.loop n s t i m b exit) k
  | leave : safe (t n s) → eval (t n s) = false → Finishes o (exit s) k →
      Finishes o (.loop n s t i m b exit) k

-- The semantic statement mentions no verification conditions.
def TotalCorrect (p : Program A B) :=
  ∀ w a o, Valid w.ledger w.own → p.spec.borrow w a → p.deps w o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      Finishes o (p.body w a) (.halt (fun r => claim (p.spec.post w a r) ∧ p.spec.borrow w a)))

def Inv (i : Expr Bool) (m : Expr Int) := claim i ∧ safe m ∧ 0 ≤ eval m

def vc (w : World) (o : Calls) {α : Type} : Cmd α → (α → Prop) → Prop
  | .reject, _ => False
  | .ret e, q => safe e ∧ q (eval e)
  | .bind e k, q => safe e ∧ vc w o (k (eval e)) q
  | .branch e y n, q => safe e ∧ (eval e = true → vc w o y q) ∧ (eval e = false → vc w o n q)
  | .call id c a k, q => safe a ∧ Meets w o id c ∧ c.borrow w (eval a) ∧
      claim (c.pre w (eval a)) ∧ ∀ r, claim (c.post w (eval a) r) → vc w o (k r) q
  | .loop n s t i m b exit, q =>
      Inv (i n s) (m n s) ∧ ∀ j x, Inv (i j x) (m j x) →
        safe (t j x) ∧
        (eval (t j x) = true → vc w o (b j x) (fun result => match result with
          | .step u => Inv (i (j+1) u) (m (j+1) u) ∧ eval (m (j+1) u) < eval (m j x)
          | .stop u => vc w o (exit u) q
          | .returned r => q r)) ∧
        (eval (t j x) = false → vc w o (exit x) q)

theorem sound (w : World) (o : Calls) (c : Cmd α) (q : α → Prop) (k : Stack α)
    (next : ∀ a, q a → Finishes o (.ret (.pure a)) k)
    (h : vc w o c q) : Finishes o c k := by
  induction c with
  | reject => exact False.elim h
  | ret e =>
    obtain ⟨hSafe, hPost⟩ := h
    cases next _ hPost with
    | done _ hFinal => exact .done hSafe hFinal
    | pop _ hRest => exact .pop hSafe hRest
  | bind e f ih =>
    obtain ⟨hSafe, hContinue⟩ := h
    have hRest : Finishes o (f (eval e)) k := ih _ _ _ next hContinue
    exact .bind hSafe hRest
  | branch e yes no ihYes ihNo =>
    obtain ⟨hSafe, hYes, hNo⟩ := h
    cases hGuard : eval e with
    | true =>
      have hThen : Finishes o yes k := ihYes _ _ next (hYes hGuard)
      exact .yes ⟨hSafe, hGuard⟩ hThen
    | false =>
      have hElse : Finishes o no k := ihNo _ _ next (hNo hGuard)
      exact .no hSafe hGuard hElse
  | call id spec args f ih =>
    obtain ⟨hSafe, hMeets, hBorrow, hPre, hContinue⟩ := h
    obtain ⟨result, hReturned, hPost⟩ := hMeets _ hBorrow hPre
    have hRest : Finishes o (f result) k := ih result _ _ next (hContinue result hPost)
    exact .call hSafe hReturned hRest
  | loop n s test inv measure body exit ihBody ihExit =>
    obtain ⟨hInitial, hStep⟩ := h
    have hTerminates : ∀ bound : Nat, ∀ j x, Inv (inv j x) (measure j x) →
        (eval (measure j x)).toNat = bound →
        Finishes o (.loop j x test inv measure body exit) k := by
      intro bound
      induction bound using Nat.strongRecOn with
      | ind bound ihSmaller =>
        intro j x hInv hBound
        obtain ⟨hSafe, hEnter, hLeave⟩ := hStep j x hInv
        cases hGuard : eval (test j x) with
        | false =>
          have hExit : Finishes o (exit x) k := ihExit x _ _ next (hLeave hGuard)
          exact .leave hSafe hGuard hExit
        | true =>
          let resumeLoop := resume j test inv measure body exit
          have hBody : Finishes o (body j x) (.push resumeLoop k) := by
            -- Let the VC supply the dependent postcondition for each control path.
            refine ihBody j x _ _ ?_ (hEnter hGuard)
            intro result hResult
            have hRest : Finishes o (resumeLoop result) k := by
              cases result with
              | returned a => exact next a hResult
              | stop u => exact ihExit u _ _ next hResult
              | step u =>
                obtain ⟨hPreserved, hDecrease⟩ := hResult
                have hNonnegative : 0 ≤ eval (measure (j + 1) u) := hPreserved.2.2
                have hSmaller : (eval (measure (j + 1) u)).toNat < bound := by omega
                exact ihSmaller _ hSmaller (j + 1) u hPreserved rfl
            exact .pop (by simp [safe]) hRest
          exact .enter ⟨hSafe, hGuard⟩ hBody
    exact hTerminates _ n s hInitial rfl

theorem verify (p : Program A B)
    (proof : ∀ w a o, Valid w.ledger w.own → p.spec.borrow w a → p.deps w o →
      safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
        vc w o (p.body w a) (fun r => claim (p.spec.post w a r)))) :
    TotalCorrect p := by
  intro w a o hValid hBorrow hDeps
  obtain ⟨hPreSafe, hBody⟩ := proof w a o hValid hBorrow hDeps
  let post := fun r => claim (p.spec.post w a r)
  let final := Stack.halt (fun r => post r ∧ p.spec.borrow w a)
  have hReturn : ∀ r, post r → Finishes o (.ret (.pure r)) final := by
    intro r hPost
    exact .done (by simp [safe]) ⟨hPost, hBorrow⟩
  have hRun : eval (p.spec.pre w a) = true → Finishes o (p.body w a) final :=
    fun hPre => sound w o _ post final hReturn (hBody hPre)
  exact ⟨hPreSafe, hRun⟩

end GV

-- Keep the returned tuple intact so one equality can rewrite all its fields.
macro "go_expressions " access:ident : tactic => `(tactic| (
  simp [GV.claim, GV.safe, GV.eval, -Prod.forall,
    GV.lift1, GV.lift2, GV.safe_both, GV.eval_both, GV.safe_either, GV.eval_either,
    GV.read, GV.lookup, GV.byteAt,
    GV.byteSlice, GV.concat, GV.Slice.borrow, GV.Slice.writable,
    GV.Slice.readRegion, GV.Slice.writeRegion, GV.checkRegion,
    GV.appendOne,
    GV.Dict.borrow, GV.Dict.writable, GV.Ref.borrow, GV.Ref.writable,
    GV.deref, GV.setRef, GV.setSlice, GV.setMap, GV.World.full,
    GV.elements, GV.indices, GV.allPred] at $access ⊢
))

-- The tactic only applies the proved rule and simplifies its premises.
macro "go_conditions " prog:term : tactic => `(tactic| (
  apply GV.verify
  intro w args o valid access deps
  -- Simplify deps last to preserve the binder order used by rename_i.
  simp only [$prog:term, GV.rangeLoop, GV.vc, GV.Inv] at access ⊢
  go_expressions access
  all_goals simp [$prog:term] at deps
))

macro "go_verify " prog:term : tactic => `(tactic| (
  go_conditions $prog:term
  all_goals try simp only [GV.Slice.sameView, GV.Dict.sameView, GV.Ref.sameView, and_true, eq_self]
  all_goals try grind
))

namespace GV
open Lean Meta Elab Tactic

-- Optional proof presentation. Split the rule's conjunctions before
-- unfolding safety checks, invariants, contract formulas or helper premises.
private partial def splitVC (g : MVarId) (path : Name) : MetaM (List MVarId) :=
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    if ty.isAppOf ``And then
      let mut rest := []
      for part in ← g.applyConst ``And.intro do
        rest := rest ++ (← splitVC part path)
      return rest
    if let .forallE _ dom _ _ := ty then
      let label := if dom.isAppOf ``GV.Inv then "iteration" else "given"
      return ← splitVC (← g.intro1P).2 (path.str label)
    let label :=
      if ty.isConstOf ``False then "unreachable"
      else if ty.isAppOf ``GV.safe then "safety"
      else if ty.isAppOf ``GV.Inv then "invariant"
      else if ty.isAppOf ``GV.Meets then "callee"
      else if ty.isAppOf ``LT.lt then "progress"
      else if ty.isAppOf ``GV.claim then "contract"
      else "resources"
    g.setTag (path.str label)
    return [g]

elab "split_goals" : tactic => liftMetaTactic fun g => splitVC g .anonymous

macro "go_obligations " prog:term : tactic => `(tactic| (
  apply GV.verify
  intro w args o valid access deps
  simp only [$prog:term, GV.rangeLoop, GV.vc] at access deps ⊢
  split_goals
))

end GV

-- An explicit simp set lets automation unfold every translated callee contract
-- without changing the simplification behavior of handwritten proofs.
register_simp_attr go_helpers

namespace GV.Automation
theorem maxSigned (x y : BitVec n) :
    (maxWord x y).toInt = max x.toInt y.toInt := by
  by_cases h : x.toInt < y.toInt
  · simp [maxWord, h, Int.max_eq_right (Int.le_of_lt h)]
  · simp [maxWord, h, Int.max_eq_left (Int.le_of_not_gt h)]

theorem toNatMax (x y : Int) :
    (max x y).toNat = max x.toNat y.toNat := by omega

theorem succMax (n : Nat) : max 1 (n + 1) = n + 1 := by omega

-- A guard can establish nonemptiness after simplification has already
-- reduced offset + 0 to offset. Instantiate the borrow at the view's start.
theorem borrowStart {w : World} {id offset size : Nat}
    (borrow : ∀ i, i < size → 0 < w.own (id, offset + i))
    (h : 0 < size) : 0 < w.own (id, offset) :=
  borrow 0 h

theorem writeStart {own capacity : Shares} {id offset size : Nat}
    (write : ∀ i, i < size → own (id, offset + i) = capacity (id, offset + i))
    (h : 0 < size) : own (id, offset) = capacity (id, offset) :=
  write 0 h

-- A multi-result helper can supply an index together with a success flag.
theorem guardedWitness {p : Prop} {n : Nat} {test : Nat → Prop} {i : Int}
    (h : p ∨ (0 ≤ i ∧ i < ↑n) ∧ test i.toNat) :
    p ∨ ∃ j, j < n ∧ test j := by
  rcases h with hGuard | ⟨hBounds, hValue⟩
  · exact Or.inl hGuard
  · have hIndex : i.toNat < n := by omega
    exact Or.inr ⟨i.toNat, hIndex, hValue⟩

-- Slice positions are nonnegative naturals until represented as Go ints.
theorem wordEqZero {n : Nat} (fits : n < wordLimit) : (word n = 0#64) ↔ n = 0 := by
  have hForward : word n = 0#64 → n = 0 := by
    intro hZero
    have hSigned : (n : Int) = 0 := by
      calc
        (n : Int) = (word n).toInt := (signed_word fits).symm
        _         = 0 := by simp [hZero]
    exact Int.ofNat_inj.mp hSigned
  exact ⟨hForward, fun h => by simp [h]⟩

theorem makeSliceOk {site limit : Nat} {n c : Int} {zero : α}
    (hn : 0 ≤ n) (hc : n ≤ c) (hb : c.toNat ≤ limit) (hw : c.toNat < wordLimit) :
    makeSlice site limit zero n c =
      .pure ⟨List.replicate c.toNat zero, site, 0, n.toNat, c.toNat, false, true,
        by simp; omega⟩ := by
  have h : 0 ≤ n ∧ n ≤ c ∧ c.toNat ≤ limit ∧ c.toNat < wordLimit := ⟨hn, hc, hb, hw⟩
  simp only [makeSlice, dif_pos h]

theorem defaultSlice : (default : Slice α) = ⟨[], 0, 0, 0, 0, true, false, by simp⟩ := rfl

theorem wordSucc (n : Nat) : word (n + 1) = word n + 1#64 :=
  BitVec.ofNat_add n 1

theorem wordToNat {a : Word} (h : 0 ≤ a.toInt) : word a.toInt.toNat = a := by
  have hNat : a.toInt.toNat = a.toNat := by
    have hSign : a.msb = false := by
      apply Bool.eq_false_iff.mpr
      intro hSign
      exact (Int.not_lt.mpr h) (BitVec.toInt_neg_of_msb_true hSign)
    simp [BitVec.toInt_eq_toNat_of_msb hSign]
  simp [word, hNat]

theorem wordInj {m n : Nat} (hm : m < wordLimit) (hn : n < wordLimit) :
    word m = word n ↔ m = n := by
  have forward : word m = word n → m = n := by
    intro h
    have hInt : (m : Int) = n := by rw [← signed_word hm, h, signed_word hn]
    exact Int.ofNat_inj.mp hInt
  exact ⟨forward, congrArg word⟩

theorem wordOne {n : Nat} (h : n < wordLimit) : (word n = 1#64) ↔ n = 1 :=
  wordInj h (by decide)

-- A nil or empty-capacity owner needs no slots. Any actual slot must
-- belong to private storage, including when a helper reused capacity.
theorem ownerShare {s : Slice α} {w : World} {slot : Loc}
    (hOwner : s.fresh = true ∨ s.capacity = 0) (hSpace : 0 < s.capacity) :
    (w.forSlice s.fresh).own slot = w.ledger.capacity slot := by
  have hPrivate : s.fresh = true := hOwner.resolve_right (Nat.ne_of_gt hSpace)
  exact hPrivate ▸ World.localOwn w slot

-- A property of the first `k` positions extends to `k` itself. Loop
-- counters are Go ints, so the bound on the new position is an `Int`.
theorem extendedCounter {Q : Nat → Prop} {k : Int} (hk : 0 ≤ k)
    (hBefore : ∀ j : Nat, (j : Int) < k → Q j) (hLast : Q k.toNat) :
    ∀ i : Nat, (i : Int) < k + 1 → Q i := by
  intro i hi
  by_cases h : (i : Int) = k
  · have hIndex : i = k.toNat := by omega
    exact hIndex ▸ hLast
  · exact hBefore i (by omega)

-- The same extension when the counter's prefix is at least `c` positions.
theorem extendedCounterMax {Q : Nat → Prop} {c k : Int} (hk : 0 ≤ k)
    (hBefore : ∀ j : Nat, (j : Int) < max c k → Q j) (hLast : Q k.toNat) :
    ∀ i : Nat, (i : Int) < max c (k + 1) → Q i := by
  intro i hi
  by_cases h : (i : Int) = k
  · have hIndex : i = k.toNat := by omega
    exact hIndex ▸ hLast
  · exact hBefore i (by omega)

-- The same step over natural positions, as the heap model states them.
theorem extendedCounterNatMax {Q : Nat → Prop} {c k : Nat}
    (hBefore : ∀ j : Nat, j < max c k → Q j) (hLast : Q k) :
    ∀ i : Nat, i < max c (k + 1) → Q i := by
  intro i hi
  by_cases h : i = k
  · exact h ▸ hLast
  · exact hBefore i (by omega)

-- A bound that admits only the first position.
theorem onlyFirst {Q : Nat → Prop} (h : Q 0) : ∀ i : Nat, (i : Int) < max 1 0 → Q i := by
  intro i hi
  have hZero : i = 0 := by omega
  exact hZero ▸ h

theorem extendedPrefix [Inhabited α] {xs ys : List α} {a b n i : Nat}
    (hLast : xs[a + n]?.getD default = ys[b + n]?.getD default)
    (hBefore : ∀ j, j < n → xs[a + j]?.getD default = ys[b + j]?.getD default)
    (hIndex : i < n + 1) :
    xs[a + i]?.getD default = ys[b + i]?.getD default := by
  by_cases h : i = n
  · exact h ▸ hLast
  · exact hBefore i (by omega)

theorem wordSub {m n : Nat} (h : n ≤ m) : word (m - n) = word m - word n := by
  have hSum : word (m - n) + word n = word m := by
    simp only [word, ← BitVec.ofNat_add, Nat.sub_add_cancel h]
  calc
    word (m - n) = word (m - n) + word n - word n := (BitVec.add_sub_cancel _ _).symm
    _            = word m - word n := by rw [hSum]

-- Unify the value first. This selects either the existing witness in the
-- invariant or the current index, then leaves just the bound for arithmetic.
theorem indexMember {α : Type} {f : Nat → α} {x : α} {n i : Nat}
    (eq : f i = x) (hi : i < n) : ∃ j, j < n ∧ f j = x :=
  ⟨i, hi, eq⟩

-- The current and final observations can rule out the last position.
theorem nextIndex {i : Int} {n : Nat} (hBound : i < ↑n)
    (hBefore : i.toNat ≠ n - 1) : i + 1 < ↑n := by omega

theorem beforeLast {i : Int} {n : Nat} (hBound : i < ↑n)
    (hBefore : i.toNat ≠ n - 1) : i < ↑n - 1 := by
  have hNext : i + 1 < ↑n := nextIndex hBound hBefore
  omega

-- A witness also proves that the result inherits every common predicate.
theorem indexPredicate {α : Type} {f : Nat → α} {x : α} {n : Nat} {P : α → Prop}
    (h : ∃ j, j < n ∧ f j = x) : (∃ j, j < n ∧ ¬ P (f j)) ∨ P x := by
  obtain ⟨j, hIndex, rfl⟩ := h
  by_cases hPredicate : P (f j)
  · exact Or.inr hPredicate
  · exact Or.inl ⟨j, hIndex, hPredicate⟩

-- Introduce size/capacity/backing facts from the actual slice projections
-- in scope. Nested loop states become available after introducing binders.
open Lean Meta Elab Tactic in
elab "go_slice_bounds" : tactic => liftMetaTactic1 fun g => g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  let collect (e : Lean.Expr) := e.forEach fun t => do
    if t.isAppOfArity ``Slice.size 2 && !t.hasLooseBVars && !t.appArg!.isAppOf ``eval &&
        !t.appArg!.isAppOf ``Slice.push then
      slices.modify (·.insert t.appArg!)
  collect (← g.getType)
  for h in ← getLCtx do
    unless h.isImplementationDetail do collect h.type
  let mut goal := g
  for s in ← slices.get do
    let proof ← mkAppM ``Slice.fits #[s]
    let fact ← inferType proof
    unless (← getLCtx).any fun h => h.type == fact do
      goal := (← goal.note `fits proof).2
  return goal

end GV.Automation

namespace GV
open Lean Meta Elab Tactic

-- Multiple borrows produce a conjunction of independent capabilities.
-- Make every conjunct available to apply_assumption after branch guards
-- have simplified any nil parents.
private partial def shareFacts (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
  let t := (← instantiateMVars (← inferType h)).consumeMData
  if t.isAppOf ``And then
    let g ← shareFacts g (← mkAppM ``And.left #[h])
    return ← shareFacts g (← mkAppM ``And.right #[h])
  if (t.find? (·.isAppOf ``World.own)).isSome then
    return (← g.note `share h).2
  return g

-- A prefix guard and an invariant can supply the same index bound.
-- Keep one copy so simplifying each with the other cannot erase both.
elab "go_unique_facts" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut seen : Lean.ExprSet := {}
  let mut goal := g
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      let t := h.type.consumeMData
      if seen.contains t && (← isProp t) then
        goal ← goal.tryClear h.fvarId
      else
        seen := seen.insert t
  return goal

elab "go_has_owner" : tactic => liftMetaTactic1 fun g => g.withContext do
  for h in ← getLCtx do
    let t := h.type.consumeMData
    if t.isAppOf ``Or && (t.find? (·.isAppOf ``Slice.fresh)).isSome then
      return g
  failure

-- Revert the latest natural index `i` with a bound `↑i < n`, so the goal
-- reads `∀ i, ↑i < n → Q i` and a lemma about all bounded indices applies.
elab "go_revert_index" : tactic => liftMetaTactic1 fun g => g.withContext do
  for h in (← getLCtx).decls.toList.reverse.filterMap id do
    if h.isImplementationDetail then continue
    let t := (← instantiateMVars h.type).consumeMData
    unless t.isAppOfArity ``LT.lt 4 do continue
    let lhs := (t.getArg! 2).consumeMData
    unless lhs.isAppOfArity ``Nat.cast 3 do continue
    let x := lhs.appArg!
    unless x.isFVar do continue
    let (_, goal) ← g.revert #[x.fvarId!]
    return goal
  failure

-- Instantiate each hypothesis `∀ i : Nat, P i → Q i` at the latest
-- natural `j` for which `P j` is in scope. Matching is reducible only.
elab "go_instantiate" : tactic => liftMetaTactic1 fun g => g.withContext do
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  let some j := decls.reverse.find? (fun d => d.type.consumeMData.isConstOf ``Nat) | failure
  let mut goal := g
  for h in decls do
    let .forallE _ dom body _ := (← instantiateMVars h.type).consumeMData | continue
    unless dom.consumeMData.isConstOf ``Nat do continue
    let .forallE _ prem _ _ := body.instantiate1 (.fvar j.fvarId) | continue
    if prem.hasLooseBVars then continue
    for d in decls do
      if ← withReducible (isDefEq d.type prem) then
        goal := (← goal.note `inst (mkApp2 (.fvar h.fvarId) (.fvar j.fvarId) (.fvar d.fvarId))).2
        break
  return goal

elab "go_has_store" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (·.isAppOf ``List.set)).isSome do failure
  return g

elab "go_has_views" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (fun e => e.isAppOf ``subslice || e.isAppOf ``rebase)).isSome do
    failure
  return g

elab "go_has_buffers" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (fun e => e.isAppOf ``makeSlice || e.isAppOf ``Slice.push)).isSome do
    failure
  return g

elab "go_share_facts" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut goal := g
  if ((← instantiateMVars (← g.getType)).find? (·.isAppOf ``World.own)).isSome then
    for h in ← getLCtx do
      if !h.isImplementationDetail && (← instantiateMVars h.type).consumeMData.isAppOf ``And then
        goal ← shareFacts goal h.toExpr
  return goal

-- Label the simplified atoms independently of binder names and store slots.
-- go_obligations still exposes the unsimplified verification rule.
elab "go_atoms" : tactic => liftMetaTactic fun g => do
  let parent ← g.getTag
  let goals ← splitVC g .anonymous
  for h in goals, i in [1:goals.length+1] do
    let ty ← instantiateMVars (← h.getType)
    let mentions (name : Name) := (ty.find? (·.isAppOf name)).isSome
    let kind :=
      if mentions ``World.own then "permission"
      else if ty.isAppOf ``Meets then "callee"
      else if mentions ``Exists then "witness"
      else if ty.isAppOf ``LT.lt || ty.isAppOf ``LE.le then "bound"
      else "property"
    h.setTag (parent.str (kind ++ toString i))
  return goals

end GV

-- Only remove the signed modulus when its range premises are proved. The
-- second split exposes prefix extensions and reads after a backing list set.
-- Each failed search leaves the corresponding goal for the proof author.
syntax "go_pipeline " term:max "(" tacticSeq ")" "(" tacticSeq ")" : tactic
macro_rules | `(tactic| go_pipeline $prog:term ($cheap) ($deep)) => `(tactic| (
  apply GV.verify
  intro w args o valid access deps
  -- Discharge calls before unfolding their contracts. Split conjunctions
  -- of claims before expanding the safety checks for each expression.
  simp only [$prog:term, GV.rangeLoop, GV.vc, GV.Inv] at access deps ⊢
  try simp only [deps, true_and, and_true]
  clear deps
  try simp only [go_helpers, GV.claim_both]
  go_expressions access
  all_goals try simp [GV.Slice.sameView, GV.Dict.sameView, GV.Ref.sameView,
    GV.Slice.get, GV.Slice.afterAppend, GV.Automation.defaultSlice,
    GV.Automation.maxSigned, GV.Automation.toNatMax, -Prod.forall]
  -- Introduce the size preconditions before separating allocation goals.
  all_goals try
    go_has_buffers
    intros
  -- Expose loop state before rewriting frame equalities and index bounds.
  all_goals repeat' apply And.intro
  all_goals
    intros
    go_slice_bounds
    go_unique_facts
    try
      go_has_views
      simp (disch := first | rfl | omega | simp)
        [GV.subslice, GV.rebase, dif_pos, GV.safe, GV.eval, GV.Automation.wordSub, Nat.add_assoc,
          List.getElem?_set, GV.Ledger.positive, -Prod.forall] at *
    try
      go_has_buffers
      try simp +contextual (disch := omega) only [GV.Automation.makeSliceOk, GV.safe, GV.eval,
        GV.Automation.wordInj, GV.Automation.wordToNat] at *
      try simp +contextual (disch := omega) only [GV.signed_word, Int.toNat_natCast,
        GV.Slice.pushSize, GV.Slice.pushNil, GV.Slice.pushCapacity, GV.Slice.pushRead,
        GV.Slice.pushIndex, GV.Automation.wordSucc] at *
      try simp (disch := omega) only [GV.Slice.pushFresh]
    try simp +contextual (disch := first | assumption | omega) only [*, GV.signed_word,
      Int.bmod_eq_of_le, Int.toNat_add, Int.toNat_natCast, Int.toNat_one,
      List.getElem?_set, List.getElem?_replicate_of_lt, GV.Ledger.positive,
      GV.Automation.wordEqZero, GV.Automation.wordInj] at *
  all_goals try simp [GV.Automation.succMax, Nat.forall_lt_succ_right, -Prod.forall] at *
  -- When a freshly made slice was passed to a helper, the allocation
  -- can occur only in hypotheses about the returned view.
  all_goals try
    go_has_owner
    simp +contextual (disch := omega) only [GV.Automation.makeSliceOk, GV.safe, GV.eval] at *
    try simp +contextual (disch := omega) only [← GV.Automation.wordSucc, GV.Automation.wordInj,
      GV.signed_word, Int.toNat_natCast] at *
    try simp +contextual (disch := omega) [*, GV.signed_word, GV.Ledger.positive,
      Nat.forall_lt_succ_right, GV.Automation.wordInj] at *
    try simp [*, GV.word]
    all_goals try ($cheap)
  all_goals go_atoms
  all_goals
    go_slice_bounds
    try simp only [forall_and, imp_and] at access
    go_share_facts
  -- A helper's length and ownership facts enter scope after go_atoms.
  all_goals try
    go_has_owner
    first
    | omega
    | (rw [GV.Automation.ownerShare] <;> first | (with_reducible apply GV.Ledger.positive) | assumption | omega | ($cheap))
    | (simp +contextual (disch := omega) only [← GV.Automation.wordSucc,
         GV.Automation.wordInj, GV.Automation.wordOne, GV.signed_word, Int.toNat_natCast] at *
       all_goals try omega
       all_goals try simp +contextual (disch := omega) only [*, GV.Automation.wordInj,
         GV.signed_word, Int.toNat_natCast] at *
       all_goals first
         | omega
         | (apply GV.Automation.extendedPrefix; assumption; assumption; omega)
         | ($cheap))
  all_goals
    first
    -- Match hypotheses without unfolding the model. In particular, decide
    -- index bounds before searching for a lemma whose conclusion matches.
    | (with_reducible assumption)
    | omega
    | (with_reducible apply_assumption <;> omega)
    | (with_reducible apply GV.Ledger.positive)
    | (go_has_buffers
       first
       | (apply Classical.or_iff_not_imp_left.mpr; intro
          try apply congrArg GV.word
          apply GV.Slice.pushCapacity
          omega)
       | (simp (disch := omega) [GV.Slice.pushIndex, GV.Slice.pushFresh,
            GV.Ledger.positive, Classical.or_iff_not_imp_left] <;> done)
       | (simp [GV.Slice.push, GV.Slice.afterAppend, GV.Ledger.positive] <;> done)
       | rfl)
    | (apply Classical.or_iff_not_imp_left.mpr; intro h; rw [Classical.byContradiction h]; decide)
    | (unfold GV.subslice; split <;> first | omega |
        simp (disch := omega) [GV.safe, GV.eval, GV.Automation.wordSub])
    | (apply GV.Automation.guardedWitness; assumption)
    | (apply GV.Automation.indexMember; (first | assumption | rfl); omega)
    | (apply GV.Automation.indexPredicate; apply GV.Automation.indexMember;
        (first | assumption | rfl); omega)
    | (apply GV.Automation.indexPredicate; exact ⟨0, by omega, rfl⟩)
    | (apply GV.Automation.nextIndex; omega; intro hLast; simp only [hLast] at *; contradiction)
    | (apply GV.Automation.beforeLast; omega; intro hLast; simp only [hLast] at *; contradiction)
    | (apply GV.Automation.borrowStart; assumption; omega)
    | (apply GV.Automation.writeStart; assumption; omega)
    | (apply BitVec.eq_of_toInt_eq
       simp only [GV.size_signed, GV.capacity_signed]
       omega)
    | (go_has_store
       simp (disch := first | omega | (simp only [List.length_set]; omega))
         [List.getElem?_set, List.getElem_set, if_pos]
       all_goals simp only [← BitVec.toInt_inj, BitVec.toInt_zero] <;> omega)
    | (apply Int.le_trans; apply Int.le_of_lt; assumption; apply_assumption; omega)
    | (split <;> (try split) <;> (try simp) <;> first | omega | ($deep))
    -- A witness below a loop counter: the current position or an earlier one.
    | (refine ⟨_, ?_, rfl⟩; omega)
    | (refine ⟨_, ?_, ‹_›⟩; omega)
    -- A bound on the positions before a counter, extended by one position.
    | (go_revert_index
       first
       | apply GV.Automation.extendedCounter
       | apply GV.Automation.extendedCounterMax
       all_goals first | omega | (simp only [Int.toNat_natCast]; omega) | (intro j hj; go_instantiate; omega) | (intro j hj; ($cheap)))
    -- A bound that admits only the first position.
    | (exact ⟨0, by omega, by simp⟩)
    | (go_revert_index
       apply GV.Automation.onlyFirst
       simp)
    -- A callee's frame equalities arrive after its postconditions.
    -- Normalize the inherited indices once those equalities are in scope.
    | (simp +contextual (disch := omega) only [*, GV.signed_word, Int.bmod_eq_of_le,
        Int.toNat_natCast, Int.toNat_sub, Int.toNat_sub'] at *
       first | assumption | (apply_assumption <;> omega) | (simp_all; done))
    | ($deep)
    | (simp only [BitVec.mul_two, BitVec.two_mul] <;> done)
    -- Retry with ordinary unfolding for goals that depend on definitions.
    | (apply_assumption <;> omega)
    | skip
))
-- Search tactics are slow on goals they cannot close. `go_auto_quick` runs
-- only directed steps and leaves the rest open for an explicit proof.
macro "go_auto_quick " prog:term : tactic => `(tactic| go_pipeline $prog:term (fail) (fail))

macro "go_auto " prog:term : tactic => `(tactic|
  go_pipeline $prog:term (grind only) (grind (splits := 6) [GV.World.localOwn, GV.Ledger.positive]))


