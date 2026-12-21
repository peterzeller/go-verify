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


def allPred (α : Type) (body : (α → Prop) → Expr Bool) : Expr Bool :=
  .quant true (fun _ => True) body

def maxWord (x y : BitVec n) := if x.toInt < y.toInt then y else x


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

-- The evaluation lemmas of `go_mem_words`, built once at import instead of
-- on every call. Registered here because a simp set must come from an
-- imported module.
register_simp_attr go_mem_words_simp

-- The expression layer `go_mem_vcs` evaluates in each fact and condition.
register_simp_attr go_mem_norm_simp
