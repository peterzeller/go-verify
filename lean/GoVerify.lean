import Lean

namespace GV
abbrev Word := BitVec 32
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

-- Heap and shares are immutable in this read-only fragment.
structure View where
  xs : List Word
  arrayId : Nat
  offset : Nat
  heap : Ledger
  own : Shares

def View.loc (v : View) (i : Nat) : Loc := (v.arrayId, v.offset + i)
def View.fits (v : View) := v.xs.length < 2147483648
def View.matches (v : View) :=
  Valid v.heap v.own ∧ ∀ i (hi : i < v.xs.length), v.heap.value (v.loc i) = v.xs[i]
def View.borrow (v : View) := ∀ i, i < v.xs.length → 0 < v.own (v.loc i)

theorem read_preserves {v : View} (ok : v.matches) (b : v.borrow)
    (i : Nat) (hi : i < v.xs.length) :
    0 < v.own (v.loc i) ∧ v.heap.value (v.loc i) = v.xs[i] ∧ v.borrow :=
  ⟨b i hi, ok.2 i hi, b⟩

abbrev Store := Nat → Word
def put (s : Store) (i : Nat) (x : Word) : Store := fun j => if j = i then x else s j
def word (n : Nat) := BitVec.ofNat 32 n
theorem signed_word {n : Nat} (h : n < 2147483648) : (word n).toInt = (n : Int) := by
  rw [word, BitVec.toInt_ofNat, Int.bmod_eq_self_of_le] <;> omega
theorem signed_inc {x : Word} (h : x.toInt < 2147483647) :
    (x + 1).toInt = x.toInt + 1 := by
  have lo : -2147483648 ≤ x.toInt := by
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
theorem index_step {n : Nat} {i : Int} (fits : n < 2147483648)
    (lo : 1 ≤ i) (guard : i < ↑n) :
    i.toNat < n ∧
    (i + 1).bmod 4294967296 = i + 1 ∧
    (i + 1).toNat = i.toNat + 1 ∧
    (0 ≤ i + 1 ∧ i + 1 ≤ ↑n) := by
  refine ⟨by omega, Int.bmod_eq_self_of_le (by omega) (by omega), by omega, ?_⟩
  omega

theorem prefix_complete {n : Nat} {i : Int} (done : ↑n ≤ i) : n ≤ i.toNat := by
  omega

inductive E where
  | lit (n : Nat)
  | slot (i : Nat)
  | len
  | read (index : E)
  | add (a b : E)
  | sub (a b : E)
  | max (a b : E)

inductive MathE where
  | signed (e : E)
  | num (z : Int)
  | add (a b : MathE)
  | sub (a b : MathE)

inductive F where
  | yes
  | eq (a b : MathE)
  | lt (a b : MathE)
  | le (a b : MathE)
  | conj (a b : F)
  | disj (a b : F)
  | imp (a b : F)
  | neg (a : F)
  | every (i : Nat) (count : E) (body : F)
  | someVal (i : Nat) (count : E) (body : F)
  | allPred (i : Nat) (body : F)
  | app (i : Nat) (arg : E)

def atIndex (v : View) (x : Word) : Word := v.xs[x.toInt.toNat]?.getD 0

def eval (v : View) (s : Store) : E → Word
  | .lit n => word n
  | .slot i => s i
  | .len => word v.xs.length
  | .read e => atIndex v (eval v s e)
  | .add a b => eval v s a + eval v s b
  | .sub a b => eval v s a - eval v s b
  | .max a b => if (eval v s a).toInt < (eval v s b).toInt then eval v s b else eval v s a

def safe (v : View) (s : Store) : E → Prop
  | .read e => safe v s e ∧ 0 ≤ (eval v s e).toInt ∧
      (eval v s e).toInt.toNat < v.xs.length ∧
      0 < v.own (v.loc (eval v s e).toInt.toNat)
  | .add a b | .sub a b | .max a b => safe v s a ∧ safe v s b
  | _ => True

def number (v : View) (s : Store) : MathE → Int
  | .signed e => (eval v s e).toInt
  | .num z => z
  | .add a b => number v s a + number v s b
  | .sub a b => number v s a - number v s b

def defined (v : View) (s : Store) : MathE → Prop
  | .signed e => safe v s e
  | .num _ => True
  | .add a b | .sub a b => defined v s a ∧ defined v s b

abbrev Preds := Nat → Word → Prop
def holds (v : View) (s : Store) (p : Preds) : F → Prop
  | .yes => True
  | .eq a b => number v s a = number v s b
  | .lt a b => number v s a < number v s b
  | .le a b => number v s a ≤ number v s b
  | .conj a b => holds v s p a ∧ holds v s p b
  | .disj a b => holds v s p a ∨ holds v s p b
  | .imp a b => holds v s p a → holds v s p b
  | .neg a => ¬ holds v s p a
  | .every i n f => ∀ x ∈ v.xs.take (eval v s n).toInt.toNat, holds v (put s i x) p f
  | .someVal i n f => ∃ x ∈ v.xs.take (eval v s n).toInt.toNat, holds v (put s i x) p f
  | .allPred i f => ∀ P : Word → Prop, holds v s (fun j => if j = i then P else p j) f
  | .app i x => p i (eval v s x)

def well (v : View) (s : Store) (p : Preds) : F → Prop
  | .yes => True
  | .eq a b | .lt a b | .le a b => defined v s a ∧ defined v s b
  | .conj a b => well v s p a ∧ (holds v s p a → well v s p b)
  | .disj a b => well v s p a ∧ (¬ holds v s p a → well v s p b)
  | .imp a b => well v s p a ∧ (holds v s p a → well v s p b)
  | .neg a => well v s p a
  | .every i n f | .someVal i n f =>
    safe v s n ∧ 0 ≤ (eval v s n).toInt ∧ (eval v s n).toInt.toNat ≤ v.xs.length ∧
    ∀ x ∈ v.xs.take (eval v s n).toInt.toNat, well v (put s i x) p f
  | .allPred i f => ∀ P : Word → Prop, well v s (fun j => if j = i then P else p j) f
  | .app _ x => safe v s x

def truth (v : View) (s : Store) := holds v s (fun _ _ => False)
def ready (v : View) (s : Store) := well v s (fun _ _ => False)
def claim (v : View) (s : Store) (f : F) := ready v s f ∧ truth v s f
structure Contract where
  pre : F
  borrow : Bool
  post : F

-- A scalar call has no heap effects. None denotes failure to return normally.
abbrev Calls := Nat → Word → Word → Option Word
def args (a b : Word) : Store := put (put (fun _ => 0) 1 a) 2 b
def Meets (v : View) (o : Calls) (id : Nat) (c : Contract) :=
  ∀ a b, claim v (args a b) c.pre →
    ∃ r, o id a b = some r ∧ claim v (put (args a b) 0 r) c.post

inductive Cmd where
  | skip
  | set (i : Nat) (a : E)
  | ret (a : E)
  | seq (a b : Cmd)
  | branch (test : F) (a b : Cmd)
  | loop (test inv : F) (measure : MathE) (body : Cmd)
  | each (k idx value : Nat) (inv : F) (body : Cmd)
  | call (dst id : Nat) (spec : Contract) (a b : E)

structure Program where
  body : Cmd
  contract : Contract
  deps : List (Nat × Contract) := []

def bindItem (v : View) (s : Store) (k i j : Nat) :=
  put (put s i (word k)) j (v.xs[k]?.getD 0)

-- One constructor per machine step, indexed by the remaining control stack.
-- The inductive derivation is finite. Each instruction has mutually exclusive
-- successors. A stuck state, failed access or infinite execution has no proof.
inductive Finishes (v : View) (o : Calls) (R : Word → Prop) : List Cmd → Store → Prop where
  | ret : safe v s a → R (eval v s a) → Finishes v o R (.ret a :: k) s
  | skip : Finishes v o R k s → Finishes v o R (.skip :: k) s
  | seq : Finishes v o R (a :: b :: k) s → Finishes v o R (.seq a b :: k) s
  | set : safe v s a → Finishes v o R k (put s i (eval v s a)) →
      Finishes v o R (.set i a :: k) s
  | yes : claim v s f → Finishes v o R (a :: k) s →
      Finishes v o R (.branch f a b :: k) s
  | no : ready v s f → ¬truth v s f → Finishes v o R (b :: k) s →
      Finishes v o R (.branch f a b :: k) s
  | enter : claim v s f → Finishes v o R (body :: .loop f inv m body :: k) s →
      Finishes v o R (.loop f inv m body :: k) s
  | leave : ready v s f → ¬truth v s f → Finishes v o R k s →
      Finishes v o R (.loop f inv m body :: k) s
  | item : n < v.xs.length → 0 < v.own (v.loc n) →
      Finishes v o R (body :: .each (n+1) i j inv body :: k) (bindItem v s n i j) →
      Finishes v o R (.each n i j inv body :: k) s
  | stop : v.xs.length ≤ n → Finishes v o R k s →
      Finishes v o R (.each n i j inv body :: k) s
  | call : safe v s a → safe v s b → o callee (eval v s a) (eval v s b) = some r →
      Finishes v o R k (put s i r) → Finishes v o R (.call i callee c a b :: k) s

-- s is the entry store. Slot 0 denotes the result. The read-only machine
-- threads the identical heap and permissions through every step, by type.
def TotalCorrect (p : Program) :=
  ∀ (v : View) (o : Calls) (s : Store), v.fits → v.matches →
    (p.contract.borrow = true → v.borrow) →
    (∀ d ∈ p.deps, Meets v o d.1 d.2) →
    ready v s p.contract.pre ∧
    (truth v s p.contract.pre →
      Finishes v o (fun r => claim v (put s 0 r) p.contract.post ∧
        (p.contract.borrow = true → v.borrow)) [p.body] s)

def Inv (v : View) (s : Store) (f : F) (m : MathE) :=
  claim v s f ∧ defined v s m ∧ 0 ≤ number v s m

def iterInv (v : View) (s : Store) (n i : Nat) (inv : F) :=
  n ≤ v.xs.length ∧ claim v (put s i (word n)) inv

-- Continuation-based verification conditions. Q handles fallthrough, R return.
def vc (v : View) (o : Calls) (R : Word → Prop) :
    Cmd → (Store → Prop) → Store → Prop
  | .ret a, _, s => safe v s a ∧ R (eval v s a)
  | .skip, Q, s => Q s
  | .seq a b, Q, s => vc v o R a (vc v o R b Q) s
  | .set i a, Q, s => safe v s a ∧ Q (put s i (eval v s a))
  | .branch f a b, Q, s => ready v s f ∧
      (truth v s f → vc v o R a Q s) ∧ (¬truth v s f → vc v o R b Q s)
  | .loop f inv m body, Q, s =>
      Inv v s inv m ∧ ∀ t, Inv v t inv m →
        ready v t f ∧
        (truth v t f → vc v o R body
          (fun u => Inv v u inv m ∧ number v u m < number v t m) t) ∧
        (¬truth v t f → Q t)
  | .each start i j inv body, Q, s =>
      iterInv v s start i inv ∧ ∀ n t, iterInv v t n i inv →
        (n < v.xs.length → 0 < v.own (v.loc n) ∧
          vc v o R body (fun u => iterInv v u (n+1) i inv) (bindItem v t n i j)) ∧
        (v.xs.length ≤ n → Q t)
  | .call i id c a b, Q, s =>
      safe v s a ∧ safe v s b ∧ Meets v o id c ∧
      claim v (args (eval v s a) (eval v s b)) c.pre ∧
      ∀ r, claim v (put (args (eval v s a) (eval v s b)) 0 r) c.post → Q (put s i r)

theorem sound (v : View) (o : Calls) (R : Word → Prop) (c : Cmd)
    (Q : Store → Prop) (k : List Cmd) (s : Store)
    (next : ∀ t, Q t → Finishes v o R k t)
    (h : vc v o R c Q s) : Finishes v o R (c :: k) s := by
  induction c generalizing Q k s with
  | ret => exact .ret h.1 h.2
  | skip => exact .skip (next s h)
  | set => exact .set h.1 (next _ h.2)
  | seq a b ha hb =>
    exact .seq (ha _ _ s (fun t ht => hb Q k t next ht) h)
  | branch f a b ha hb =>
    by_cases g : truth v s f
    · exact .yes ⟨h.1,g⟩ (ha _ _ s next (h.2.1 g))
    · exact .no h.1 g (hb _ _ s next (h.2.2 g))
  | call =>
    obtain ⟨ha,hb,hm,pre,post⟩ := h
    obtain ⟨r,hr,hp⟩ := hm _ _ pre
    exact .call ha hb hr (next _ (post r hp))
  | loop f inv m body ih =>
    obtain ⟨init,step⟩ := h
    suffices ∀ z t, Inv v t inv m → (number v t m).toNat = z →
        Finishes v o R (.loop f inv m body :: k) t from this _ s init rfl
    intro z
    induction z using Nat.strongRecOn with
    | ind z rec =>
      intro t ht hz
      obtain ⟨ok,yes,no⟩ := step t ht
      by_cases g : truth v t f
      · apply Finishes.enter ⟨ok,g⟩
        refine ih _ _ _ ?_ (yes g)
        intro u hu
        have hn := hu.1.2.2
        have hd := hu.2
        exact rec _ (by omega) u hu.1 rfl
      · exact .leave ok g (next t (no g))
  | each start i j inv body ih =>
    obtain ⟨init,step⟩ := h
    suffices ∀ z n t, iterInv v t n i inv → v.xs.length - n = z →
        Finishes v o R (.each n i j inv body :: k) t from this _ start s init rfl
    intro z
    induction z using Nat.strongRecOn with
    | ind z rec =>
      intro n t ht hz
      obtain ⟨yes,no⟩ := step n t ht
      by_cases g : n < v.xs.length
      · obtain ⟨access,bodyVC⟩ := yes g
        apply Finishes.item g access
        refine ih _ _ _ ?_ bodyVC
        intro u hu
        exact rec _ (by omega) (n+1) u hu rfl
      · exact .stop (by omega) (next t (no (by omega)))

theorem verify (p : Program)
    (proof : ∀ (v : View) (o : Calls) (s : Store), v.fits → v.matches →
      (p.contract.borrow = true → v.borrow) →
      (∀ d ∈ p.deps, Meets v o d.1 d.2) →
      ready v s p.contract.pre ∧
      (truth v s p.contract.pre →
        vc v o (fun r => claim v (put s 0 r) p.contract.post ∧
          (p.contract.borrow = true → v.borrow)) p.body (fun _ => False) s)) :
    TotalCorrect p := by
  intro v o s fits hmem access deps
  obtain ⟨pre,body⟩ := proof v o s fits hmem access deps
  exact ⟨pre,fun h => sound _ _ _ _ _ _ s (fun _ hf => False.elim hf) (body h)⟩
end GV

namespace GV
@[simp] theorem word_zero : word 0 = 0 := rfl
@[simp] theorem word_one : word 1 = 1 := rfl

-- The proof term still passes through verify and sound. No external solver.
macro "go_conditions " prog:term : tactic => `(tactic| (
  apply GV.verify
  intro v o s fits heap access deps
  have sz := GV.signed_word fits
  simp [ $prog:term, GV.vc, GV.Inv, GV.iterInv, GV.bindItem, GV.claim, GV.ready,
    GV.well, GV.truth, GV.holds, GV.defined, GV.number, GV.eval, GV.safe,
    GV.put, sz ] at access deps ⊢
))
end GV
namespace GV
open Lean Meta Elab Tactic

-- Split only the logical scaffolding of vc. Leave user formulas intact.
-- The label and traversal order affect presentation, never proof validity.
private partial def splitVC (g : MVarId) (path : Name) : MetaM (List MVarId) :=
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    if ty.isAppOf ``And then
      let parts ← g.applyConst ``And.intro
      let mut rest := []
      for part in parts do
        rest := rest ++ (← splitVC part path)
      return rest
    if let .forallE _ dom _ _ := ty then
      let branch :=
        if dom.isAppOf ``GV.truth then "taken"
        else if dom.isAppOf ``Not then "otherwise"
        else if dom.isAppOf ``GV.Inv || dom.isAppOf ``GV.iterInv then "iteration"
        else "given"
      return ← splitVC (← g.intro1P).2 (path.str branch)
    let label :=
      if ty.isAppOf ``GV.safe then "read"
      else if ty.isAppOf ``GV.ready then "defined"
      else if ty.isAppOf ``GV.Inv || ty.isAppOf ``GV.iterInv then "invariant"
      else if ty.isAppOf ``GV.Meets then "callee"
      else if ty.isAppOf ``LT.lt then "progress"
      else if ty.isAppOf ``GV.claim then "contract"
      else "resources"
    g.setTag (path.str label)
    return [g]

elab "split_goals" : tactic => liftMetaTactic fun g => splitVC g .anonymous

macro "go_verify " prog:term : tactic => `(tactic| (
  apply GV.verify
  intro v o s fits heap access deps
  have sz := GV.signed_word fits
  simp only [$prog:term, GV.vc] at access deps ⊢
  split_goals
  all_goals simp [GV.Inv, GV.iterInv, GV.bindItem, GV.claim, GV.ready,
    GV.well, GV.truth, GV.holds, GV.defined, GV.number, GV.eval, GV.safe,
    GV.put, sz] at *
))
end GV
