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
    Join l q (fun a => p a - q a) p := by
  exact ⟨v, fun a => Nat.add_sub_of_le (h a)⟩

theorem recombine {l : Ledger} {p q r : Shares} (h : Join l p q r) :
    Valid l (fun a => p a + q a) ∧ (fun a => p a + q a) = r := by
  have e := funext h.2
  exact ⟨e.symm ▸ h.1, e⟩

theorem noDoubleWrite {l : Ledger} {p q r : Shares} (h : Join l p q r)
    (a : Loc) (readable : 0 < p a) : q a < l.capacity a := by
  have := h.1 a
  have := h.2 a
  omega

def word (n : Nat) : Word := BitVec.ofNat 64 n
theorem signed_word {n : Nat} (h : n < wordLimit) : (word n).toInt = (n : Int) := by
  rw [word, BitVec.toInt_ofNat, Int.bmod_eq_self_of_le] <;> omega
theorem signed_inc {x : Word} (h : x.toInt < 9223372036854775807) :
    (x + 1).toInt = x.toInt + 1 := by
  have lo : -wordLimit ≤ x.toInt := by
    rw [BitVec.toInt_eq_msb_cond]
    split
    · rename_i h
      rw [BitVec.msb_eq_decide] at h
      simp at h
      omega
    · omega
  rw [BitVec.toInt_add, Int.bmod_eq_self_of_le] <;> simp <;> omega

-- Recover the index from the guard and invariant. Proofs using this lemma
-- do not need the translator's numeric store slots or word modulus.
theorem index_step {n : Nat} {i : Int} (fits : n < wordLimit)
    (lo : 1 ≤ i) (guard : i < ↑n) :
    i.toNat < n ∧
    (i + 1).bmod 18446744073709551616 = i + 1 ∧
    (i + 1).toNat = i.toNat + 1 ∧
    (0 ≤ i + 1 ∧ i + 1 ≤ ↑n) := by
  refine ⟨by omega, Int.bmod_eq_self_of_le (by omega) (by omega), by omega, ?_⟩
  omega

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

open scoped Classical in
noncomputable def eval {α : Type} : Expr α → α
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
  | .pure _ | .test _ => True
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
  fits : size ≤ capacity ∧ offset + capacity ≤ backing.length ∧
    capacity < wordLimit ∧ (nil = true → capacity = 0)

instance : Inhabited (Slice α) := ⟨⟨[], 0, 0, 0, 0, true, by simp⟩⟩

def Slice.borrow (w : World) (s : Slice α) :=
  ∀ i, i < s.size → 0 < w.own (s.id, s.offset + i)

def Slice.writable (w : World) (s : Slice α) :=
  ∀ i, i < s.size → w.full (s.id, s.offset + i)

@[simp] theorem size_signed (s : Slice α) : (word s.size).toInt = ↑s.size :=
  signed_word (Nat.lt_of_le_of_lt s.fits.1 s.fits.2.2.1)

@[simp] theorem capacity_signed (s : Slice α) : (word s.capacity).toInt = ↑s.capacity :=
  signed_word s.fits.2.2.1

def read [Inhabited α] (w : World) (s : Slice α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ 0 < w.own (s.id,s.offset + i.toNat))
    (s.backing.getD (s.offset + i.toNat) default)

def setSlice (w : World) (s : Slice α) (i : Int) (x : α) : Expr (Slice α) :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ w.full (s.id,s.offset + i.toNat))
    {s with backing := s.backing.set (s.offset + i.toNat) x, fits := by simpa using s.fits}

def subslice (s : Slice α) (lo hi : Int) : Expr (Slice α) :=
  if h : 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity then
    .pure ⟨s.backing, s.id, s.offset + lo.toNat, hi.toNat - lo.toNat,
      s.capacity - lo.toNat, s.nil, by
        obtain ⟨_,cap,bound,nil⟩ := s.fits
        exact ⟨by omega, by omega, by omega, fun e => by have := nil e; omega⟩⟩
  else .guard False s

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

def Slice.get [Inhabited α] (s : Slice α) (i : Nat) :=
  s.backing.getD (s.offset + i) default

-- Element quantification and index quantification both traverse positions.
-- A logical prefix only observes the visible slice, never spare capacity.
def elements [Inhabited α] (w : World) (all : Bool) (s : Slice α) (n : Int)
    (body : α → Expr Bool) : Expr Bool :=
  .bind (.guard (0 ≤ n ∧ n.toNat ≤ s.size ∧
    ∀ i, i < n.toNat → 0 < w.own (s.id, s.offset + i)) ()) fun _ =>
    .bounded all n.toNat (fun i => body (s.get i))

def indices (all : Bool) (s : Slice α) (n : Int) (body : Word → Expr Bool) : Expr Bool :=
  .bind (.guard (0 ≤ n ∧ n.toNat ≤ s.size) ()) fun _ =>
    .bounded all n.toNat (fun i => body (word i))

def allPred (α : Type) (body : (α → Prop) → Expr Bool) : Expr Bool :=
  .quant true (fun _ => True) body

def maxWord (x y : BitVec n) := if x.toInt < y.toInt then y else x

-- Writes preserve the identity and shape of a borrowed view.
def Slice.sameView (a b : Slice α) :=
  b.size = a.size ∧ b.id = a.id ∧ b.offset = a.offset ∧ b.capacity = a.capacity ∧ b.nil = a.nil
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

-- A loop body either continues with a new state or returns from the
-- surrounding function. Annotations are ignored by the execution rules.
inductive Cmd : Type → Type 1 where
  | ret {α} (e : Expr α) : Cmd α
  | bind {σ α} (e : Expr σ) (k : σ → Cmd α) : Cmd α
  | branch {α} (e : Expr Bool) (yes no : Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : Expr A) (k : B → Cmd α) : Cmd α
  | loop {σ α} (n : Nat) (s : σ) (test inv : Nat → σ → Expr Bool)
      (measure : Nat → σ → Expr Int) (body : Nat → σ → Cmd (Sum σ α)) (exit : σ → Cmd α) : Cmd α

-- Capture the initial length once. The hidden counter is a natural number
-- independent of any assignments to the Go range variables.
def rangeLoop (size : Nat) (s : σ) (inv : Nat → σ → Expr Bool)
    (body : Nat → σ → Cmd (Sum σ α)) (exit : σ → Cmd α) : Cmd α :=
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
    (body : Nat → σ → Cmd (Sum σ α)) (exit : σ → Cmd α) : Sum σ α → Cmd α
  | .inl s => .loop (n+1) s test inv m body exit
  | .inr a => .ret (.pure a)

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
  | .ret e, q => safe e ∧ q (eval e)
  | .bind e k, q => safe e ∧ vc w o (k (eval e)) q
  | .branch e y n, q => safe e ∧ (eval e = true → vc w o y q) ∧ (eval e = false → vc w o n q)
  | .call id c a k, q => safe a ∧ Meets w o id c ∧ c.borrow w (eval a) ∧
      claim (c.pre w (eval a)) ∧ ∀ r, claim (c.post w (eval a) r) → vc w o (k r) q
  | .loop n s t i m b exit, q =>
      Inv (i n s) (m n s) ∧ ∀ j x, Inv (i j x) (m j x) →
        safe (t j x) ∧
        (eval (t j x) = true → vc w o (b j x) (fun result => match result with
          | .inl u => Inv (i (j+1) u) (m (j+1) u) ∧ eval (m (j+1) u) < eval (m j x)
          | .inr r => q r)) ∧
        (eval (t j x) = false → vc w o (exit x) q)

theorem sound (w : World) (o : Calls) (c : Cmd α) (q : α → Prop) (k : Stack α)
    (next : ∀ a, q a → Finishes o (.ret (.pure a)) k)
    (h : vc w o c q) : Finishes o c k := by
  induction c with
  | ret e =>
    obtain ⟨ok,post⟩ := h
    cases next _ post with
    | done _ p => exact .done ok p
    | pop _ p => exact .pop ok p
  | bind e f ih => exact .bind h.1 (ih _ _ _ next h.2)
  | branch e y n hy hn =>
    cases he : eval e with
    | true => exact .yes ⟨h.1,he⟩ (hy _ _ next (h.2.1 he))
    | false => exact .no h.1 he (hn _ _ next (h.2.2 he))
  | call id c a f ih =>
    obtain ⟨ok,meets,access,pre,post⟩ := h
    obtain ⟨r,returned,hr⟩ := meets _ access pre
    exact .call ok returned (ih r _ _ next (post r hr))
  | loop n s t i m b exit ih done =>
    obtain ⟨init,step⟩ := h
    suffices ∀ z j x, Inv (i j x) (m j x) → (eval (m j x)).toNat = z →
        Finishes o (.loop j x t i m b exit) k from this _ n s init rfl
    intro z
    induction z using Nat.strongRecOn with
    | ind z rec =>
      intro j x inv hz
      obtain ⟨ok,yes,no⟩ := step j x inv
      cases he : eval (t j x) with
      | false => exact .leave ok he (done _ _ _ next (no he))
      | true =>
        apply Finishes.enter ⟨ok,he⟩
        refine ih _ _ _ _ ?_ (yes he)
        intro r hr
        apply Finishes.pop (by simp [safe])
        cases r with
        | inr a => exact next a hr
        | inl u =>
          obtain ⟨hu,dec⟩ := hr
          have := hu.2.2
          exact rec _ (by omega) _ u hu rfl

theorem verify (p : Program A B)
    (proof : ∀ w a o, Valid w.ledger w.own → p.spec.borrow w a → p.deps w o →
      safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
        vc w o (p.body w a) (fun r => claim (p.spec.post w a r)))) :
    TotalCorrect p := by
  intro w a o valid access deps
  obtain ⟨ok,h⟩ := proof w a o valid access deps
  exact ⟨ok, fun pre => sound w o _ _ _ (fun r hr => .done (by simp [safe]) ⟨hr,access⟩) (h pre)⟩

end GV

-- The tactic only applies the proved rule and simplifies its premises.
macro "go_conditions " prog:term : tactic => `(tactic| (
  apply GV.verify
  intro w args o valid access deps
  simp [$prog:term, GV.vc, GV.Inv, GV.claim, GV.safe, GV.eval, GV.rangeLoop,
    GV.lift1, GV.lift2, GV.both, GV.either, GV.read, GV.lookup, GV.byteAt,
    GV.byteSlice, GV.concat, GV.Slice.borrow, GV.Slice.writable,
    GV.Dict.borrow, GV.Dict.writable, GV.Ref.borrow, GV.Ref.writable,
    GV.deref, GV.setRef, GV.setSlice, GV.setMap, GV.World.full,
    GV.elements, GV.indices, GV.allPred] at access deps ⊢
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
      if ty.isAppOf ``GV.safe then "safety"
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
  unfold maxWord
  split <;> omega

theorem toNatMax (x y : Int) :
    (max x y).toNat = max x.toNat y.toNat := by omega

theorem succMax (n : Nat) : max 1 (n + 1) = n + 1 := by omega

-- A guard can establish nonemptiness after simplification has already
-- reduced offset + 0 to offset. Instantiate the borrow at the view's start.
theorem borrowStart {w : World} {id offset size : Nat}
    (borrow : ∀ i, i < size → 0 < w.own (id, offset + i))
    (h : 0 < size) : 0 < w.own (id, offset) :=
  borrow 0 h

-- Slice positions are nonnegative naturals until represented as Go ints.
theorem wordEqZero {n : Nat} (fits : n < wordLimit) : (word n = 0#64) ↔ n = 0 := by
  constructor
  · intro h
    have e := signed_word fits
    rw [h] at e
    simp at e
    omega
  · rintro rfl
    rfl

theorem wordSub {m n : Nat} (h : n ≤ m) : word (m - n) = word m - word n := by
  have e : word m = word (m - n) + word n := by
    unfold word
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]

-- Unify the value first. This selects either the existing witness in the
-- invariant or the current index, then leaves just the bound for arithmetic.
theorem indexMember {α : Type} {f : Nat → α} {x : α} {n i : Nat}
    (eq : f i = x) (hi : i < n) : ∃ j, j < n ∧ f j = x :=
  ⟨i,hi,eq⟩

-- A witness also proves that the result inherits every common predicate.
theorem indexPredicate {α : Type} {f : Nat → α} {x : α} {n : Nat} {P : α → Prop}
    (h : ∃ j, j < n ∧ f j = x) : (∃ j, j < n ∧ ¬ P (f j)) ∨ P x := by
  obtain ⟨j,hj,rfl⟩ := h
  by_cases hp : P (f j)
  · exact Or.inr hp
  · exact Or.inl ⟨j,hj,hp⟩

-- Introduce size/capacity/backing facts from the actual slice projections
-- in scope. Nested loop states become available after introducing binders.
open Lean Meta Elab Tactic in
elab "go_slice_bounds" : tactic => liftMetaTactic1 fun g => g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  let collect (e : Lean.Expr) := e.forEach fun t => do
    if t.isAppOfArity ``Slice.size 2 && !t.hasLooseBVars && !t.appArg!.isAppOf ``eval then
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
macro "go_auto " prog:term : tactic => `(tactic| (
  simp only [$prog:term, go_helpers]
  go_conditions $prog:term
  all_goals
    rename_i w args o valid access deps
    try simp only [deps, true_and, and_true]
  all_goals try simp [GV.Slice.sameView, GV.Dict.sameView, GV.Ref.sameView,
    GV.Slice.get, GV.Automation.maxSigned, GV.Automation.toNatMax]
  -- Expose loop state before rewriting frame equalities and index bounds.
  all_goals repeat' apply And.intro
  all_goals
    intros
    go_slice_bounds
    try simp +contextual (disch := first | assumption | omega) only [*, GV.signed_word,
      Int.bmod_eq_self_of_le, Int.toNat_add, Int.toNat_ofNat, Int.toNat_one,
      List.getElem?_set, GV.Ledger.positive, GV.Automation.wordEqZero] at *
  all_goals try simp [GV.Automation.succMax, Nat.forall_lt_succ_right] at *
  all_goals go_atoms
  all_goals
    go_slice_bounds
    go_share_facts
    first
    | assumption
    | (apply Classical.or_iff_not_imp_left.mpr; intro h; rw [Classical.byContradiction h]; decide)
    | (unfold GV.subslice; split <;> first | omega |
        simp (disch := omega) [GV.safe, GV.eval, GV.Automation.wordSub])
    | (apply GV.Automation.indexMember; (first | assumption | rfl); omega)
    | (apply GV.Automation.indexPredicate; apply GV.Automation.indexMember;
        (first | assumption | rfl); omega)
    | (apply GV.Automation.indexPredicate; exact ⟨0, by omega, rfl⟩)
    | (apply_assumption; omega)
    | (apply GV.Automation.borrowStart; assumption; omega)
    | (apply Int.le_trans; apply Int.le_of_lt; assumption; apply_assumption; omega)
    | (split <;> (try split) <;> (try simp) <;> first | omega | grind (splits := 6))
    | omega
    | grind (splits := 6)
    | (simp only [BitVec.mul_two, BitVec.two_mul] <;> done)
    | skip
))
