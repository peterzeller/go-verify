import Lean

/-!
The shared core of go-verify's Lean library: 64-bit words, exact
permission shares over a ledger, the typed expression language `Expr`
with its safety and evaluation, and lemmas and tactics that proofs over
any program use. The heap model in `Memory.lean` builds on it.
-/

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

-- A negative element of a 64-bit range.
theorem signed_ofInt {x : Int} (lo : -9223372036854775808 ≤ x) (hi : x < 9223372036854775808) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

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

-- Go strings are byte lists. Their partial operations guard the bounds.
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


/-! ## Quantifiers of contracts -/

-- Application of a function that the printer spelled out.
@[reducible] def ap {α : Sort u} {β : Sort v} (f : α → β) (a : α) : β := f a

-- All values of a type.
def every (all : Bool) (α : Type) (body : α → Expr Bool) : Expr Bool :=
  .quant all (fun _ => True) body

-- The integers from `lo` up to but excluding `hi`: first the natural numbers,
-- which are the positions of a collection, and then any negative ones.
-- `Negative` marks the second part, so that a known bound removes it.
def Negative (lo : Int) : Prop := lo < 0
-- The differential tester runs the finite range. Proofs never use this
-- version, which only replaces the compiled code of `span`.
def spanRun (all : Bool) (lo hi : Int) (natural : Nat → Expr Bool) (negative : Int → Expr Bool) :
    Expr Bool :=
  .bounded all (hi - lo).toNat fun i =>
    let x := lo + ↑i
    if 0 ≤ x then natural x.toNat else negative x

@[implemented_by spanRun]
def span (all : Bool) (lo hi : Int) (natural : Nat → Expr Bool) (negative : Int → Expr Bool) :
    Expr Bool :=
  let a := .quant all (fun i : Nat => lo ≤ ↑i ∧ ↑i < hi) natural
  let b := .quant all (fun x : Int => Negative lo ∧ lo ≤ x ∧ x < 0 ∧ x < hi) negative
  if all then both a b else either a b

def integers (all : Bool) (lo hi : Int) (body : Int → Expr Bool) : Expr Bool :=
  span all lo hi (fun i => body ↑i) body

-- The machine integers between two values of the same type, so nothing in
-- between wraps around. The second form is for 64 bits.
def range (all : Bool) (n : Nat) (lo hi : Int) (body : BitVec n → Expr Bool) : Expr Bool :=
  span all lo hi (fun i => body (BitVec.ofNat n i)) (fun x => body (BitVec.ofInt n x))
def between (all : Bool) (lo hi : Int) (body : Word → Expr Bool) : Expr Bool :=
  span all lo hi (fun i => body (word i)) (fun x => body (BitVec.ofInt 64 x))

-- The common ranges from zero.
def naturals (all : Bool) (hi : Int) (body : Int → Expr Bool) : Expr Bool :=
  .bounded all hi.toNat (fun i => body ↑i)
def indices (all : Bool) (hi : Int) (body : Word → Expr Bool) : Expr Bool :=
  .bounded all hi.toNat (fun i => body (word i))

-- Splitting off the negative numbers leaves the plain meaning of a range.
theorem integers_all {lo hi : Int} {body : Int → Expr Bool} :
    eval (integers true lo hi body) = true ↔ ∀ x, lo ≤ x → x < hi → eval (body x) = true := by
  simp only [integers, span, if_true, eval_both, eval, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨natural, negative⟩ x low high
    by_cases h : 0 ≤ x
    · simpa [Int.toNat_of_nonneg h] using natural x.toNat (by omega)
    · exact negative x ⟨by unfold Negative; omega, by omega⟩
  · exact fun h => ⟨fun i hi => h i hi.1 hi.2, fun x hx => h x hx.2.1 hx.2.2.2⟩

theorem integers_any {lo hi : Int} {body : Int → Expr Bool} :
    eval (integers false lo hi body) = true ↔ ∃ x, lo ≤ x ∧ x < hi ∧ eval (body x) = true := by
  simp only [integers, span, Bool.false_eq_true, if_false, eval_either, eval, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨i, hi.1, hi.2, h⟩
    · exact ⟨x, hx.2.1, hx.2.2.2, h⟩
  · intro ⟨x, low, high, h⟩
    by_cases pos : 0 ≤ x
    · exact .inl ⟨x.toNat, by omega, by simpa [Int.toNat_of_nonneg pos] using h⟩
    · exact .inr ⟨x, ⟨by unfold Negative; omega, by omega⟩, h⟩

-- A range that starts at a position has no negative numbers.
theorem low_natural {lo : Int} (h : 0 ≤ lo) : Negative lo ↔ False :=
  ⟨fun low => by unfold Negative at low; omega, False.elim⟩

-- The elements of a sequence or the bytes of a string.
def items (all : Bool) (zero : α) (l : List α) (body : α → Expr Bool) : Expr Bool :=
  .bounded all l.length (fun i => body (l.getD i zero))

def members {γ : Type} [Membership α γ] (all : Bool) (s : γ) (body : α → Expr Bool) : Expr Bool :=
  .quant all (fun x => x ∈ s) body

/-! ## Contents values

A sequence is a list. The other contents values are functions with finite
support, so two of them are equal exactly if they have the same members. -/

section Contents
open scoped Classical

theorem withoutDuplicates (l : List α) : ∃ r : List α, r.Nodup ∧ ∀ a, a ∈ r ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x l ih =>
    obtain ⟨r, hr, h⟩ := ih
    by_cases hx : x ∈ l
    · refine ⟨r, hr, fun a => ⟨fun ha => .tail _ ((h a).mp ha), fun ha => ?_⟩⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (h a).mpr hx
      · exact (h a).mpr ha
    · refine ⟨x :: r, List.nodup_cons.mpr ⟨fun hr' => hx ((h x).mp hr'), hr⟩, fun a => ?_⟩
      simp [h]

@[ext] structure SetOf (α : Type) where
  has : α → Prop
  finite : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ has a

instance : Membership α (SetOf α) := ⟨SetOf.has⟩

namespace SetOf

@[ext] theorem same {s t : SetOf α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  cases s; cases t
  simp only [mk.injEq]
  exact funext fun a => propext (h a)

-- The members of `l` that satisfy `p`.
def choose (l : List α) (p : α → Prop) : SetOf α where
  has a := a ∈ l ∧ p a
  finite := by
    obtain ⟨r, hr, h⟩ := withoutDuplicates (l.filter fun a => decide (p a))
    exact ⟨r, hr, by simpa using h⟩

def of (l : List α) : SetOf α where
  has a := a ∈ l
  finite := withoutDuplicates l

def add (s t : SetOf α) : SetOf α where
  has a := a ∈ s ∨ a ∈ t
  finite := by
    obtain ⟨l, _, hl⟩ := s.finite
    obtain ⟨m, _, hm⟩ := t.finite
    obtain ⟨r, hr, h⟩ := withoutDuplicates (l ++ m)
    exact ⟨r, hr, fun a => by rw [h a, List.mem_append, hl a, hm a]; rfl⟩

private theorem restrict (s : SetOf α) (p : α → Prop) :
    ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ s ∧ p a := by
  obtain ⟨l, _, hl⟩ := s.finite
  obtain ⟨r, hr, h⟩ := withoutDuplicates (l.filter fun a => decide (p a))
  exact ⟨r, hr, fun a => by rw [h a, List.mem_filter, hl a, decide_eq_true_eq]; rfl⟩

def inter (s t : SetOf α) : SetOf α := ⟨fun a => a ∈ s ∧ a ∈ t, restrict s (· ∈ t)⟩
def sub (s t : SetOf α) : SetOf α := ⟨fun a => a ∈ s ∧ ¬a ∈ t, restrict s (¬· ∈ t)⟩
def subset (s t : SetOf α) : Prop := ∀ a, a ∈ s → a ∈ t
noncomputable def size (s : SetOf α) : Nat := s.finite.choose.length

theorem eq_iff {s t : SetOf α} : s = t ↔ ∀ a, a ∈ s ↔ a ∈ t :=
  ⟨fun h _ => h ▸ Iff.rfl, same⟩
@[simp, grind =] theorem mem_of {l : List α} : a ∈ of l ↔ a ∈ l := Iff.rfl
@[simp, grind =] theorem mem_add {s t : SetOf α} : a ∈ s.add t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
@[simp, grind =] theorem mem_inter {s t : SetOf α} : a ∈ s.inter t ↔ a ∈ s ∧ a ∈ t := Iff.rfl
@[simp, grind =] theorem mem_sub {s t : SetOf α} : a ∈ s.sub t ↔ a ∈ s ∧ ¬a ∈ t := Iff.rfl

-- The size counts any list of the members without duplicates.
theorem size_eq (s : SetOf α) {l : List α} (hl : l.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ s) :
    s.size = l.length := by
  obtain ⟨hr, hm⟩ := s.finite.choose_spec
  refine List.Perm.length_eq (List.perm_iff_count.mpr fun a => ?_)
  rw [hr.count, hl.count]
  have := (hm a).trans (h a).symm
  by_cases ha : a ∈ l <;> simp [this, ha]

@[simp, grind =] theorem size_nil : (of ([] : List α)).size = 0 :=
  size_eq _ .nil fun _ => Iff.rfl

theorem size_insert (s : SetOf α) (h : ¬a ∈ s) : (s.add (of [a])).size = s.size + 1 := by
  obtain ⟨l, hl, hm⟩ := s.finite
  rw [size_eq s hl hm, size_eq _ (l := a :: l)
    (List.nodup_cons.mpr ⟨fun hx => h ((hm a).mp hx), hl⟩) fun b => ?_]
  · rfl
  · simp only [List.mem_cons, mem_add, mem_of, List.not_mem_nil, or_false, hm b]
    exact Or.comm

end SetOf

noncomputable def occurrences (a : α) (l : List α) : Nat := l.count a

@[ext] structure MultisetOf (α : Type) where
  count : α → Nat
  finite : ∃ l : List α, ∀ a, occurrences a l = count a

instance : Membership α (MultisetOf α) := ⟨fun s a => 0 < s.count a⟩

namespace MultisetOf

@[ext] theorem same {s t : MultisetOf α} (h : ∀ a, s.count a = t.count a) : s = t := by
  cases s; cases t
  simp only [mk.injEq]
  exact funext h

noncomputable def of (l : List α) : MultisetOf α := ⟨fun a => occurrences a l, l, fun _ => rfl⟩

-- Counts below those of a finite multiset have finite support.
private theorem below (f : α → Nat) (l : List α) (h : ∀ a, f a ≤ occurrences a l) :
    ∃ r : List α, ∀ a, occurrences a r = f a := by
  induction l generalizing f with
  | nil => exact ⟨[], fun a => by have := h a; simp [occurrences] at *; omega⟩
  | cons x l ih =>
    obtain ⟨r, hr⟩ := ih (fun a => if a = x then f a - 1 else f a) fun a => by
      have := h a
      simp only [occurrences, List.count_cons, beq_iff_eq] at *
      by_cases hx : a = x
      · simp [hx] at *; omega
      · simp [hx, Ne.symm hx] at *; exact this
    by_cases hx : f x = 0
    · refine ⟨r, fun a => ?_⟩
      rw [hr a]
      by_cases ha : a = x
      · simp [ha, hx]
      · simp [ha]
    · refine ⟨x :: r, fun a => ?_⟩
      have := hr a
      simp only [occurrences, List.count_cons, beq_iff_eq] at *
      by_cases ha : a = x
      · subst ha; simp at *; omega
      · simp [ha, Ne.symm ha] at *; exact this

noncomputable def add (s t : MultisetOf α) : MultisetOf α where
  count a := s.count a + t.count a
  finite := by
    obtain ⟨l, hl⟩ := s.finite
    obtain ⟨m, hm⟩ := t.finite
    exact ⟨l ++ m, fun a => by rw [← hl a, ← hm a]; simp [occurrences]⟩

def sub (s t : MultisetOf α) : MultisetOf α where
  count a := s.count a - t.count a
  finite := by
    obtain ⟨l, hl⟩ := s.finite
    exact below _ l fun a => by rw [hl a]; omega

def inter (s t : MultisetOf α) : MultisetOf α where
  count a := min (s.count a) (t.count a)
  finite := by
    obtain ⟨l, hl⟩ := s.finite
    exact below _ l fun a => by rw [hl a]; omega

def subset (s t : MultisetOf α) : Prop := ∀ a, s.count a ≤ t.count a
noncomputable def size (s : MultisetOf α) : Nat := s.finite.choose.length

@[simp, grind =] theorem count_of {l : List α} : (of l).count a = occurrences a l := rfl
@[simp, grind =] theorem count_add {s t : MultisetOf α} : (s.add t).count a = s.count a + t.count a := rfl
@[simp, grind =] theorem count_sub {s t : MultisetOf α} : (s.sub t).count a = s.count a - t.count a := rfl
@[simp, grind =] theorem count_inter {s t : MultisetOf α} :
    (s.inter t).count a = min (s.count a) (t.count a) := rfl
@[simp, grind =] theorem mem_iff {s : MultisetOf α} : a ∈ s ↔ 0 < s.count a := Iff.rfl

@[simp, grind =] theorem size_of (l : List α) : (of l).size = l.length :=
  List.Perm.length_eq (List.perm_iff_count.mpr (of l).finite.choose_spec)

theorem of_append (l m : List α) : of (l ++ m) = (of l).add (of m) :=
  same fun a => by simp [occurrences]

theorem of_eq_iff_perm {l m : List α} : of l = of m ↔ l.Perm m := by
  rw [List.perm_iff_count]
  exact ⟨fun h a => congrArg (·.count a) h, fun h => same h⟩

-- Exchanging two positions keeps the members.
theorem of_swap (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    of ((l.set i l[j]).set j l[i]) = of l :=
  of_eq_iff_perm.mpr (List.set_set_perm hi hj)

end MultisetOf

@[ext] structure DictOf (κ α : Type) where
  get : κ → Option α
  finite : ∃ l : List κ, ∀ k, get k ≠ none → k ∈ l

instance : Membership κ (DictOf κ α) := ⟨fun d k => d.get k ≠ none⟩

namespace DictOf

@[ext] theorem same {d e : DictOf κ α} (h : ∀ k, d.get k = e.get k) : d = e := by
  cases d; cases e
  simp only [mk.injEq]
  exact funext h

def empty : DictOf κ α := ⟨fun _ => none, [], fun _ h => absurd rfl h⟩

noncomputable def update (d : DictOf κ α) (k : κ) (x : α) : DictOf κ α where
  get j := if j = k then some x else d.get j
  finite := by
    obtain ⟨l, hl⟩ := d.finite
    refine ⟨k :: l, fun j hj => ?_⟩
    by_cases h : j = k
    · simp [h]
    · simp only [h, if_false] at hj
      exact .tail _ (hl j hj)

-- Reading a missing key yields the zero value, as in Go.
def getOr (d : DictOf κ α) (zero : α) (k : κ) : α := (d.get k).getD zero

def keys (d : DictOf κ α) : SetOf κ where
  has k := k ∈ d
  finite := by
    obtain ⟨l, hl⟩ := d.finite
    obtain ⟨r, hr, h⟩ := withoutDuplicates (l.filter fun k => decide (d.get k ≠ none))
    refine ⟨r, hr, fun k => ?_⟩
    rw [h k, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hk => ⟨hl k hk, hk⟩⟩

noncomputable def size (d : DictOf κ α) : Nat := d.keys.size

theorem eq_iff {d e : DictOf κ α} : d = e ↔ ∀ k, d.get k = e.get k :=
  ⟨fun h _ => h ▸ rfl, same⟩
@[simp, grind =] theorem get_empty : (empty : DictOf κ α).get k = none := rfl
@[simp, grind =] theorem get_update {d : DictOf κ α} :
    (d.update k x).get j = if j = k then some x else d.get j := rfl
@[simp, grind =] theorem mem_iff {d : DictOf κ α} : k ∈ d ↔ d.get k ≠ none := Iff.rfl
@[simp, grind =] theorem mem_keys {d : DictOf κ α} : k ∈ d.keys ↔ k ∈ d := Iff.rfl

end DictOf

end Contents

-- An element of a sequence built from others, as facts about its parts.
section Nth
variable {l m : List α} {i j : Nat} {x y : α}

theorem nth_set : (l.set j y)[i]? = some x ↔
    (i = j → i < l.length ∧ y = x) ∧ (i ≠ j → l[i]? = some x) := by
  rw [List.getElem?_set]; grind
-- An element of a concatenation is in one of the parts.
theorem some_getD_append {l m : List α} {a b : Nat} {x z : α}
    (ha : l.length = a) (hb : m.length = b) :
    (∃ i, i < a + b ∧ (l ++ m).getD i z = x) ↔
      (∃ i, i < a ∧ l.getD i z = x) ∨ (∃ i, i < b ∧ m.getD i z = x) := by
  subst ha hb
  constructor
  · intro ⟨i, hi, h⟩
    by_cases hl : i < l.length
    · exact .inl ⟨i, hl, by simpa [List.getD, List.getElem?_append_left hl] using h⟩
    · have hl := Nat.le_of_not_lt hl
      exact .inr ⟨i - l.length, by omega, by simpa [List.getD, List.getElem?_append_right hl] using h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, by omega, by simpa [List.getD, List.getElem?_append_left hi] using h⟩
    · exact ⟨l.length + i, by omega,
        by simpa [List.getD, List.getElem?_append_right (Nat.le_add_right _ _)] using h⟩

theorem nth_append : (l ++ m)[i]? = some x ↔
    (i < l.length → l[i]? = some x) ∧ (l.length ≤ i → m[i - l.length]? = some x) := by
  rw [List.getElem?_append]; grind
theorem nth_cons : (y :: l)[i]? = some x ↔
    (i = 0 → y = x) ∧ (0 < i → l[i - 1]? = some x) := by
  cases i <;> simp
theorem nth_nil : ([] : List α)[i]? = some x ↔ False := by simp
theorem nth_take : (l.take j)[i]? = some x ↔ i < j ∧ l[i]? = some x := by
  rw [List.getElem?_take]; grind
theorem getD_take (h : i < j) : (l.take j).getD i x = l.getD i x := by
  simp [List.getD, h]
theorem nth_drop : (l.drop j)[i]? = l[j + i]? := List.getElem?_drop

-- Exchanging two elements keeps the multiset.
theorem MultisetOf.of_eq_swap {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (size : m.length = l.length) (first : m[i]? = l[j]?) (second : m[j]? = l[i]?)
    (rest : ∀ k, k < l.length → k ≠ i → k ≠ j → m[k]? = l[k]?) : of m = of l := by
  have : m = (l.set i l[j]).set j l[i] := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_set, List.getElem?_set]
    have := rest k
    grind
  rw [this, of_swap l hi hj]
end Nth

-- Positions in a sequence are integers.
def seqAt (zero : α) (l : List α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < l.length) (l.getD i.toNat zero)
def seqSlice (l : List α) (lo hi : Int) : Expr (List α) :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ l.length) ((l.take hi.toNat).drop lo.toNat)
def seqWith (l : List α) (i : Int) (x : α) : Expr (List α) :=
  .guard (0 ≤ i ∧ i.toNat < l.length) (l.set i.toNat x)

-- A recursive definition calls itself through `smaller`, with its measure at
-- the call and on entry. Where the measure doesn't decrease, the definition
-- is undefined, so nothing can be concluded from its value.
def smaller (a b : Nat) (zero : α) (k : a < b → Expr α) : Expr α :=
  if h : a < b then k h else .guard False zero
theorem smaller_pos (h : a < b) (zero : α) (k : a < b → Expr α) : smaller a b zero k = k h := dif_pos h
theorem smaller_safe (a b : Nat) (zero : α) (k : a < b → Expr α) :
    safe (smaller a b zero k) ↔ ∃ h, safe (k h) := by
  unfold smaller
  split <;> rename_i h
  · exact ⟨fun s => ⟨h, s⟩, fun ⟨_, s⟩ => s⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ => absurd h' h⟩

def maxWord (x y : BitVec n) := if x.toInt < y.toInt then y else x
def minWord (x y : BitVec n) := if y.toInt < x.toInt then y else x


end GV

-- An explicit simp set lets automation unfold every translated callee contract
-- without changing the simplification behavior of handwritten proofs.
register_simp_attr go_helpers

-- Contract definitions that conditions mention by name. See `go_mem_fold`.
register_simp_attr go_mem_folded

namespace GV.Automation
theorem maxSigned (x y : BitVec n) :
    (maxWord x y).toInt = max x.toInt y.toInt := by
  by_cases h : x.toInt < y.toInt
  · simp [maxWord, h, Int.max_eq_right (Int.le_of_lt h)]
  · simp [maxWord, h, Int.max_eq_left (Int.le_of_not_gt h)]

theorem minSigned (x y : BitVec n) :
    (minWord x y).toInt = min x.toInt y.toInt := by
  by_cases h : y.toInt < x.toInt
  · simp [minWord, h, Int.min_eq_right (Int.le_of_lt h)]
  · simp [minWord, h, Int.min_eq_left (Int.le_of_not_gt h)]

theorem toNatMax (x y : Int) :
    (max x y).toNat = max x.toNat y.toNat := by omega

theorem succMax (n : Nat) : max 1 (n + 1) = n + 1 := by omega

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

theorem wordSucc (n : Nat) : word (n + 1) = word n + 1#64 :=
  BitVec.ofNat_add n 1

-- A counter step `x + 1#64` below the largest signed word adds one.
theorem signedIncLit {x : Word} (h : x.toInt < 9223372036854775807) :
    (x + 1#64).toInt = x.toInt + 1 :=
  signed_inc h

theorem toNatSucc {a : Int} (h : 0 ≤ a) : (a + 1).toNat = a.toNat + 1 := by omega

theorem wordToNat {a : Word} (h : 0 ≤ a.toInt) : word a.toInt.toNat = a := by
  have hNat : a.toInt.toNat = a.toNat := by
    have hSign : a.msb = false := by
      apply Bool.eq_false_iff.mpr
      intro hSign
      exact (Int.not_lt.mpr h) (BitVec.toInt_neg_of_msb_true hSign)
    simp [BitVec.toInt_eq_toNat_of_msb hSign]
  simp [word, hNat]

-- A word whose signed value is a natural is the word of that natural.
theorem eqWordOfToInt {x : Word} {n : Nat} (hx : 0 ≤ x.toInt) (h : x.toInt = n) :
    x = word n := by
  have hw := wordToNat hx
  rw [h, Int.toNat_natCast] at hw
  exact hw.symm

theorem wordInj {m n : Nat} (hm : m < wordLimit) (hn : n < wordLimit) :
    word m = word n ↔ m = n := by
  have forward : word m = word n → m = n := by
    intro h
    have hInt : (m : Int) = n := by rw [← signed_word hm, h, signed_word hn]
    exact Int.ofNat_inj.mp hInt
  exact ⟨forward, congrArg word⟩

theorem wordOne {n : Nat} (h : n < wordLimit) : (word n = 1#64) ↔ n = 1 :=
  wordInj h (by decide)

-- A length compared with a word literal, as `len(xs) == 2` leaves it.
theorem wordLit {n c : Nat} (hn : n < wordLimit) (hc : c < wordLimit) :
    (word n = BitVec.ofNat 64 c) ↔ n = c :=
  wordInj hn hc

-- A result compared with a comparison, as in `ensures result == (a == b)`.
theorem trueEqBeq [BEq α] [LawfulBEq α] {a b : α} : (true = (a == b)) = (a = b) := by
  rw [eq_comm (a := true), beq_iff_eq]
theorem falseEqBeq [BEq α] [LawfulBEq α] {a b : α} : (false = (a == b)) = ¬ a = b := by
  rw [eq_comm (a := false), beq_eq_false_iff_ne]

-- The signed value of a length plus or minus a literal, as in
-- `xs[len(xs):len(xs)+1]`.
theorem signedWordAdd {n c : Nat} (h : n + c < wordLimit) :
    (word n + BitVec.ofNat 64 c).toInt = ((n + c : Nat) : Int) := by
  have : word n + BitVec.ofNat 64 c = word (n + c) := by simp only [word, BitVec.ofNat_add_ofNat]
  rw [this, signed_word h]

theorem signedLitAddWord {n c : Nat} (h : n + c < wordLimit) :
    (BitVec.ofNat 64 c + word n).toInt = ((n + c : Nat) : Int) := by
  rw [BitVec.add_comm, signedWordAdd h]

-- A length minus a literal is negative for a short list, but never wraps.
theorem signedWordSub {n c : Nat} (h : n < wordLimit) (hc : c < wordLimit) :
    (word n - BitVec.ofNat 64 c).toInt = (n : Int) - c := by
  rw [BitVec.toInt_sub, signed_word h, show BitVec.ofNat 64 c = word c from rfl, signed_word hc,
    Int.bmod_eq_of_le (by omega) (by omega)]

-- Products, quotients and remainders of a length and a literal are again
-- words of a natural number.
theorem wordMulLit (n c : Nat) : word n * BitVec.ofNat 64 c = word (n * c) := by
  simp only [word, BitVec.ofNat_mul_ofNat]

theorem wordLitMul (n c : Nat) : BitVec.ofNat 64 c * word n = word (c * n) := by
  simp only [word, BitVec.ofNat_mul_ofNat]

theorem wordDivLit {n c : Nat} (hn : n < wordLimit) (hc : c < wordLimit) :
    (word n).sdiv (BitVec.ofNat 64 c) = word (n / c) := by
  have small : n / c < wordLimit := Nat.lt_of_le_of_lt (Nat.div_le_self n c) hn
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, signed_word hn, show BitVec.ofNat 64 c = word c from rfl, signed_word hc,
    signed_word small, ← Int.ofNat_tdiv]
  generalize n / c = q at small
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem wordRemLit {n c : Nat} (hn : n < wordLimit) (hc : c < wordLimit) :
    (word n).srem (BitVec.ofNat 64 c) = word (n % c) := by
  have small : n % c < wordLimit := Nat.lt_of_le_of_lt (Nat.mod_le n c) hn
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, signed_word hn, show BitVec.ofNat 64 c = word c from rfl, signed_word hc,
    signed_word small, Int.ofNat_tmod]

-- An exact remainder of a length or a position, as in `len(xs) % 2`.
theorem natTmod (n c : Nat) : ((n : Int)).tmod (c : Int) = ((n % c : Nat) : Int) := (Int.ofNat_tmod n c).symm

theorem natTmodLit (n c : Nat) :
    ((n : Int)).tmod (no_index (OfNat.ofNat c : Int)) = ((n % OfNat.ofNat c : Nat) : Int) := (Int.ofNat_tmod n c).symm

theorem addLitAdd (x : Word) (c d : Nat) :
    x + BitVec.ofNat 64 c + BitVec.ofNat 64 d = x + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

-- The integer that a conditional Go int stands for, so that arithmetic can
-- decide each branch.
theorem iteToInt (c : Prop) [Decidable c] (x y : Word) :
    (if c then x else y).toInt = if c then x.toInt else y.toInt := by split <;> rfl

theorem iteAdd (c : Prop) [Decidable c] (x y z : Word) :
    (if c then x else y) + z = if c then x + z else y + z := by split <;> rfl

theorem iteSub (c : Prop) [Decidable c] (x y z : Word) :
    (if c then x else y) - z = if c then x - z else y - z := by split <;> rfl

-- A nonnegative Go int is a natural number.
theorem natural {x : Word} (h : 0 ≤ x.toInt) : ∃ n, n < wordLimit ∧ x = word n :=
  ⟨x.toInt.toNat, by have := BitVec.toInt_lt (x := x); omega, (wordToNat h).symm⟩

-- An exact index such as `2 * i + 1` as a position.
theorem toNatMulCast {a : Nat} {x : Int} (h : 0 ≤ x) : ((a : Int) * x).toNat = a * x.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [← Int.natCast_mul, Int.toNat_natCast, Int.toNat_natCast]

theorem toNatAddCast {x : Int} {c : Nat} (h : 0 ≤ x) : (x + (c : Int)).toNat = x.toNat + c := by omega

-- A property of every byte, stated over a type that evaluates.
theorem everyByte {p : BitVec 8 → Prop} (h : ∀ i : Fin 256, p ⟨i⟩) (b : BitVec 8) : p b := h b.toFin

-- A length stated as another plus a literal, as `len(r) == len(xs) + 1`
-- leaves it. The sum must fit a signed word.
theorem wordAddLit {m n c : Nat} (hm : m < wordLimit) (hn : n + c < wordLimit) :
    (word m = word n + BitVec.ofNat 64 c) ↔ m = n + c := by
  have hSum : word n + BitVec.ofNat 64 c = word (n + c) := by
    simp only [word, BitVec.ofNat_add_ofNat]
  rw [hSum]
  exact wordInj hm hn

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

-- A length minus one, such as the last index of a nonempty slice.
theorem wordDecLit {n : Nat} (h0 : 1 ≤ n) (h : n < 9223372036854775808) :
    (word n - 1#64).toInt = (n : Int) - 1 := by
  have e : word n - 1#64 = word (n - 1) := (wordSub (m := n) (n := 1) h0).symm
  rw [e, signed_word (by omega)]
  omega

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
end GV.Automation

namespace GV
open Lean Meta Elab Tactic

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

end GV

-- Searches that failed on the goal that is being closed. A lookup only skips
-- an attempt, so it cannot affect what is proved.
initialize GV.Mem.failedSearches : IO.Ref (Std.HashSet UInt64) ← IO.mkRef {}

-- Proofs of shares, by the statement. A later condition reuses one if its
-- hypotheses are still there.
initialize GV.Mem.provedShares : IO.Ref (Std.HashMap Lean.Expr (List Lean.Expr)) ← IO.mkRef {}

-- Values that a frame could not be shown to keep, for all conditions of a
-- program, and whether a search was skipped because of that.
initialize GV.Mem.lostValues : IO.Ref (Std.HashSet UInt64 × Bool) ← IO.mkRef ({}, false)

-- The evaluation lemmas of `go_mem_words`, built once at import instead of
-- on every call. Registered here because a simp set must come from an
-- imported module.
register_simp_attr go_mem_words_simp

-- Lemmas for conditions that mention a recursive definition, which carry the
-- label. Tag your own with `@[go_mem_lemmas]` to let `go_mem_auto` use them.
register_simp_attr go_mem_lemmas
register_label_attr go_mem_recursion

-- The expression layer `go_mem_vcs` evaluates in each fact and condition.
register_simp_attr go_mem_norm_simp

-- Lengths, words and views under the bounds in scope, used on each fact as
-- it is introduced.
register_simp_attr go_mem_lengths_simp
