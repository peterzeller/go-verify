import Memory

namespace GV.Mem

/-! ## Examples

Programs in the form that the translator will print, one command per Go
statement. The proofs are by hand, with general tactics only. -/

namespace Examples

theorem safe_loadField {α β} [Mem β] (w : World) (p : Ref α) (i : Nat) :
    safe (loadField β w p i) ↔ p.nil = false ∧ 0 < w.own (p.at i) := by
  simp [loadField, load, GV.safe]

theorem eval_loadField {α β} [Mem β] (w : World) (p : Ref α) (i : Nat) :
    eval (loadField β w p i) = Mem.dec (w.heap (p.at i)) := by
  simp [loadField, load, GV.eval]

/-! `func Swap(p, q *int) { *p, *q = *q, *p }` with
`borrows write(p) && write(q)`, which makes `p` and `q` different. -/

structure SwapVars where
  p : Ref (BitVec 64)
  q : Ref (BitVec 64)

def swap : Program (Ref (BitVec 64) × Ref (BitVec 64)) Unit where
  spec := {
    keeps := fun _ (p, q) => (Access.write p.region).both (.write q.region)
    pre := fun _ (p, q) => .pure (!p.nil && !q.nil)
    post := fun w (p, q) _ w' =>
      .test ((Mem.dec (w'.heap (p.at 0)) : BitVec 64) = Mem.dec (w.heap (q.at 0)) ∧
        (Mem.dec (w'.heap (q.at 0)) : BitVec 64) = Mem.dec (w.heap (p.at 0))) }
  Vars := SwapVars
  vars := fun (p, q) => ⟨p, q⟩
  body := fun _ _ =>
    .seq (.bind (fun w s => loadField (BitVec 64) w s.q 0) fun x =>
      .bind (fun w s => loadField (BitVec 64) w s.p 0) fun y =>
      .seq (.store (fun _ s => s.p.slot 0) (fun _ _ => .pure (Mem.enc x)))
        (.store (fun _ s => s.q.slot 0) (fun _ _ => .pure (Mem.enc y))))
      (.ret fun _ _ => .pure ())

-- A pointer that is not nil has its locations in its region.
theorem at_region {p : Ref α} (h : p.nil = false) (i : Nat) : p.region (p.at i) := ⟨h, rfl⟩

example : TotalCorrect swap := by
  apply total
  rintro w q ⟨p, r⟩ o start -
  refine ⟨trivial, fun pre => ?_⟩
  simp only [swap, GV.eval, Bool.and_eq_true, Bool.not_eq_true'] at pre
  obtain ⟨hp, hq⟩ := pre
  have writes := start.writes
  have apart := start.apart
  simp only [swap, Contract.needs, Access.both, Access.write, Access.none, or_false] at writes apart
  have ep := writes _ (.inl (at_region hp 0))
  have eq := writes _ (.inr (at_region hq 0))
  have ne : p.at 0 ≠ r.at 0 := fun e =>
    (apart.1.2.2 (p.at 0)).1 (at_region hp 0) (.inr (e ▸ at_region hq 0))
  have full : ∀ {l}, w.full l → 0 < w.own l := World.full_pos
  simp only [swap, vc, safe_loadField, eval_loadField, Ref.slot, GV.safe, GV.eval, hp, hq, true_and]
  refine ⟨full eq, full ep, ep, eq, ⟨fun frame _ => ⟨start.apart, fun l hl => ?_, fun l hl => ?_⟩, fun back _ => ?_⟩⟩
  · exact start.writes l hl
  · exact start.reads l hl
  · refine ⟨trivial, ?_⟩
    simp [GV.eval, World.hold, World.write, ne, Mem.dec_enc]
    exact ⟨rfl, rfl⟩

/-! `func pick(b bool) int { n := 1; if b { n = 2 }; for i := 0; i < 3; i++ {}; return n }`
The code after the `if` appears once. The loop's invariant doesn't mention
`n`; the proof supplies that the loop keeps it. -/

structure PickVars where
  b : Bool
  n : BitVec 64
  i : BitVec 64

def pick : Program Bool (BitVec 64) where
  spec := {
    pre := fun _ _ => .pure true
    post := fun _ b r _ => .pure (r == if b then 2 else 1) }
  Vars := PickVars
  vars := fun b => ⟨b, 0, 0⟩
  body := fun _ _ =>
    .seq (.assign fun _ s => .pure { s with n := 1 }) <|
    .seq (.branch (fun _ s => .pure s.b) (.assign fun _ s => .pure { s with n := 2 }) .skip) <|
    .seq (.assign fun _ s => .pure { s with i := 0 }) <|
    .seq (.loop (fun _ s => .pure (decide (s.i.toInt < 3)))
        (fun _ s => .pure (decide (0 ≤ s.i.toInt ∧ s.i.toInt ≤ 3))) (fun _ _ => .none)
        (fun _ s => .pure (3 - s.i.toInt)) .skip
        (.assign fun _ s => .pure { s with i := s.i + 1 })) <|
    .ret fun _ s => .pure s.n

theorem noNeeds {x : Scope} (h : x.keeps = fun _ => Access.none) {d : Loc → Prop} {w : World} :
    x.Has d w .none := by
  simp [Scope.Has, h, Access.Held, Access.both, Access.none, Access.Apart, Access.any]

example : TotalCorrect pick := by
  apply total
  rintro w q b o start -
  refine ⟨trivial, fun _ => ?_⟩
  have step : ∀ i : BitVec 64, 0 ≤ i.toInt → i.toInt < 3 → (i + 1).toInt = i.toInt + 1 :=
    fun i _ _ => by
      rw [BitVec.toInt_add]
      show Int.bmod (i.toInt + 1) (2 ^ 64) = _
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have keeps : (pick.spec.scope q w b).keeps = fun _ => Access.none := rfl
  cases b <;>
  · simp only [pick, vc, GV.safe, GV.eval, true_and, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.false_eq_true, false_implies, true_implies, reduceCtorEq, and_true]
    first | refine ⟨fun _ s => s.n = 1, rfl, ?_⟩ | refine ⟨fun _ s => s.n = 2, rfl, ?_⟩
    refine ⟨⟨⟨trivial, by simp [GV.eval]⟩, trivial, by simp [GV.eval]⟩, noNeeds keeps, ?_⟩
    rintro w' ⟨b, n, i⟩ same frame valid held ⟨⟨_, hi⟩, _, _⟩
    simp only [GV.eval, decide_eq_true_eq] at hi same
    subst same
    refine ⟨fun lt => ⟨rfl, ⟨⟨trivial, ?_⟩, trivial, ?_⟩, noNeeds keeps, ?_⟩, fun ge => ⟨noNeeds keeps, ?_⟩⟩
    · replace lt : i.toInt < 3 := lt; have := step i hi.1 lt
      exact decide_eq_true (by constructor <;> show (_ : Int) ≤ _ <;> dsimp only <;> omega)
    · replace lt : i.toInt < 3 := lt; have := step i hi.1 lt; dsimp only [GV.eval]; omega
    · replace lt : i.toInt < 3 := lt; have := step i hi.1 lt; dsimp only [GV.eval]; omega
    · intro _ _; exact ⟨trivial, by simp [GV.eval]⟩

/-! A false `check` never runs, so total correctness includes each `check`
that a run meets. The permissions of a `check` must be held at that moment. -/

example (o : Calls) (w : World) (s : σ) {r : End R} {w' : World} {s' : σ} :
    ¬ Runs o (.check 1 (fun _ _ => .pure false) none) w s r w' s' := by
  intro h; cases h with | check fact _ => cases fact.2

example (o : Calls) (w : World) (s : σ) {r : End R} {w' : World} {s' : σ} {l : Loc} (h : w.own l < 1) :
    ¬ Runs o (.check 1 (fun _ _ => .pure true) (some fun _ _ => .write (· = l))) w s r w' s' := by
  intro run; cases run with | check _ held =>
    have := (held _ rfl).2.1 l rfl
    unfold World.full at this; grind

/-! `idOrNew` from Gobra's tour: the result is `this`, or a new object if
`this` is nil. It takes `write(this)` and gives `write(res)`. -/

structure IdVars where
  this : Ref (BitVec 64)
  res : Ref (BitVec 64)

def idOrNewSpec : Contract (Ref (BitVec 64)) (Ref (BitVec 64)) where
  takes := fun _ this => .write this.region
  gives := fun _ _ res _ => .write res.region
  pre := fun _ _ => .pure true
  post := fun _ _ res _ => .pure (!res.nil)

def idOrNew : Program (Ref (BitVec 64)) (Ref (BitVec 64)) where
  spec := idOrNewSpec
  Vars := IdVars
  vars := fun this => ⟨this, default⟩
  body := fun _ _ =>
    .seq (.branch (fun _ s => .pure s.this.nil)
      (.alloc (fun _ _ _ => Mem.enc (0 : BitVec 64)) fun id =>
        .assign fun _ s => .pure { s with res := Ref.new _ id })
      (.assign fun _ s => .pure { s with res := s.this })) <|
    .ret fun _ s => .pure s.res

example : TotalCorrect idOrNew := by
  apply total
  intro w q this o start _
  refine ⟨trivial, fun _ => ?_⟩
  simp only [idOrNew, vc, GV.safe, GV.eval, true_and]
  have gives : ∀ {d w'} {res : Ref (BitVec 64)}, (∀ l, res.region l → w'.full l) →
      (idOrNewSpec.scope q w this).Has d w' (.write res.region) := fun h _ _ =>
    ⟨⟨trivial, trivial, by simp [idOrNewSpec, Contract.scope, Access.Apart, Access.any, Access.none,
        Access.write]⟩, fun l hl => h l (by simpa [idOrNewSpec, Contract.scope, Access.both,
        Access.none, Access.write] using hl), fun l hl => by
        simp [idOrNewSpec, Contract.scope, Access.both, Access.none, Access.write] at hl⟩
  constructor <;> intro nil
  · refine ⟨gives fun l hl => ?_, fun _ _ => ⟨trivial, rfl⟩⟩
    simp only [Ref.region, Ref.new] at hl
    simp [World.full, World.alloc, hl.2]
  · refine ⟨gives fun l hl => start.writes l (.inr hl), fun _ _ => ⟨trivial, ?_⟩⟩
    simp [idOrNewSpec, GV.eval, nil]

-- A caller with a nil pointer gives nothing up and may write the result:
-- the share can only come from a new object.
example (o : Calls) (h : Meets o 0 idOrNewSpec) (x : Scope) (d : Loc → Prop) (w : World) :
    vc o x (.call (σ := Unit) (R := Unit) 0 idOrNewSpec (fun _ _ => .pure default) fun r =>
        .store (fun _ _ => r.slot 0) (fun _ _ => .pure (Mem.enc (5 : BitVec 64)))) d w ()
      (fun r _ w' _ => r = .next ∧ ∃ l, w.next ≤ l.1 ∧ w'.heap l = Mem.enc (5 : BitVec 64)) := by
  refine ⟨trivial, h, ⟨?_, ?_, ?_⟩, fun _ _ => ⟨trivial, rfl⟩, ?_⟩
  · simp [Contract.needs, idOrNewSpec, Access.both, Access.Apart, Access.any, Access.none, Access.write]
  · rintro l (hl | hl)
    · exact False.elim hl
    · exact absurd hl.1 (by simp [GV.eval, default])
  · rintro l (hl | hl) <;> exact False.elim hl
  · intro r w' _ _ post _ gains _ _
    have nil : r.nil = false := by simpa [GV.claim, GV.safe, GV.eval, idOrNewSpec] using post
    refine ⟨by simp [Ref.slot, GV.safe, nil], trivial, gains.full _ (.inr (at_region nil 0)), rfl, r.at 0, ?_, ?_⟩
    · refine (gains.source (r.at 0) (.inr (.inr (at_region nil 0)))).resolve_right ?_
      rintro ((hl | hl) | (hl | hl)) <;> first | exact False.elim hl | exact absurd hl.1 (by simp [GV.eval, default])
    · simp [World.write, Ref.slot, GV.eval]

/-! A wrong program: it writes after giving the permission up. No proof can
exist, since the store needs a share that `free` doesn't return. -/

def free : Contract (Ref (BitVec 64)) Unit where
  takes := fun _ p => .write p.region
  pre := fun _ _ => .pure true
  post := fun _ _ _ _ => .pure true

def useAfterFree : Program (Ref (BitVec 64)) Unit where
  spec := { free with pre := fun _ p => .pure (!p.nil) }
  Vars := Ref (BitVec 64)
  vars := id
  deps := fun _ _ o => Meets o 0 free
  body := fun _ _ =>
    .seq (.call 0 free (fun _ s => .pure s) fun _ => .skip) <|
    .seq (.store (fun _ s => s.slot 0) fun _ _ => .pure (Mem.enc (1 : BitVec 64))) <|
    .ret fun _ _ => .pure ()

-- An implementation of `free` that needs its permission and keeps it.
open Classical in
noncomputable def keeper : Calls := fun A B _ w a =>
  if h : A = Ref (BitVec 64) ∧ B = Unit then
    if ∀ l, (h.1 ▸ a : Ref (BitVec 64)).region l → w.full l then
      some (h.2 ▸ (), w.hold fun _ => 0)
    else none
  else none

example : ¬ TotalCorrect useAfterFree := by
  intro correct
  let w : World := ⟨fun l => if l.1 = 0 then 1 else 0, fun _ => .none, 1, fun _ n => n⟩
  let p : Ref (BitVec 64) := Ref.new _ 0
  have valid : w.valid := fun l => by
    by_cases h : l.1 = 0 <;> simp [w, h] <;> grind
  have meets : Meets keeper 0 free := by
    intro w' q a _ hv is _
    have full : ∀ l, a.region l → w'.full l := fun l hl => (is.2 l).1 (.inr hl)
    refine ⟨(), w'.hold fun _ => 0, fun _ => 0, ?_, ⟨Nat.le_refl _, rfl, fun l _ =>
      ⟨(hv l).1, fun _ => rfl⟩⟩, fun l => ⟨by simp only [World.hold]; grind, by simp only [World.hold]; grind,
      fun _ => rfl⟩, fun _ => ⟨by grind, by simp only [World.hold]; grind⟩, ⟨?_, fun l => ?_⟩, ⟨trivial, rfl⟩⟩
    · simp only [keeper, and_self, dite_true]; exact if_pos full
    · simp [Contract.returns, free, Access.both, Access.Apart, Access.any, Access.none]
    · simp [Contract.returns, free, Access.both, Access.none]
  have needs : (useAfterFree.spec.needs w p).Is (fun _ => 1 / 2) w.own := by
    constructor
    · simp [Contract.needs, useAfterFree, free, Access.both, Access.Apart, Access.any, Access.none, Access.write]
    · intro l
      simp only [Contract.needs, useAfterFree, free, Access.both, Access.none, Access.write, Ref.region, p,
        Ref.new, w, false_or, true_and]
      exact ⟨fun h => by simp [h], fun _ h => False.elim h, fun h _ => by simp [h]⟩
  obtain ⟨_, run⟩ := correct w (fun _ => 1 / 2) p keeper (fun _ => by grind) valid needs meets
  obtain ⟨r, w', s', back, runs, _⟩ := run rfl
  cases runs with
  | stop h ne => cases h with | call _ _ _ _ h => cases h; try exact ne rfl
  | seq h rest =>
    cases h with
    | call _ hm ho hb h =>
      cases h
      cases rest with
      | stop h ne => cases h; try exact ne rfl
      | seq h _ =>
        cases h with
        | store _ _ full =>
          simp only [keeper, and_self, dite_true] at ho
          split at ho
          · rename_i given
            simp only [Option.some.injEq, Prod.mk.injEq] at ho
            obtain ⟨_, rfl⟩ := ho
            have given := given (0, 0) ⟨rfl, rfl⟩
            simp only [World.full, World.hold] at given
            have hb := hb (0, 0)
            simp only [World.hold] at hb
            have full : settle w.own _ _ (0, 0) = 1 := full
            simp only [settle, w, if_true] at full
            grind
          · exact Option.noConfusion ho

/-! ## Data structures

`chain` is a linked list in the form that the translator prints: its values,
the nodes that belong to it and how many there are. -/

noncomputable def chain (heap : Loc → Val) (n : Ref Unit) : Owned (List (BitVec 64)) :=
  Owned.start <| Owned.ask heap (fun _ => .pure n.nil) fun c =>
    if c = true then Owned.ask heap (fun _ => .pure []) Owned.done
    else Owned.owns n.region <| Owned.ask heap (fun w => loadField (Ref Unit) w n 1) fun next =>
      Owned.sub (chain heap next) fun rest =>
        Owned.ask heap (fun w => .bind (loadField (BitVec 64) w n 0) fun x => .pure (x :: rest)) Owned.done
partial_fixpoint

go_mem_owned chain

-- The empty list owns nothing.
example (h : Loc → Val) (n : Ref Unit) (nil : n.nil = true) :
    (chain h n).ok ∧ (chain h n).val = [] ∧ (chain h n).size = 0 ∧ ∀ l, ¬ (chain h n).region l := by
  have r := chain.path1 h n nil
  exact ⟨r.1.2 trivial, (r.2 (r.1.2 trivial)).1, (r.2 (r.1.2 trivial)).2.2, fun l => ((r.2 (r.1.2 trivial)).2.1 l).1⟩

-- A circular list has no value, so no contract can lend it.
example (h : Loc → Val) (n : Ref Unit) (nil : n.nil = false) (loop : h (n.at 1) = Mem.enc n) :
    ¬ (chain h n).ok := by
  intro ok
  have r := chain.path2 h n (by simp [nil])
  rw [loop, Mem.dec_enc] at r
  have own := ((r.2 ok).2.1 (n.at 0)).2 (.inl ⟨nil, rfl⟩)
  exact (r.1.1 ok).2 _ ⟨nil, rfl⟩ own

-- A write elsewhere keeps the list.
example (w : World) (n : Ref Unit) (l : Loc) (v : Val) (ok : (chain w.heap n).ok)
    (out : ¬ (chain w.heap n).region l) : chain (w.write l v).heap n = chain w.heap n := by
  go_mem_owned_close

end Examples

end GV.Mem

open Lean in
run_cmd do
  for name in [``GV.Mem.sound, ``GV.Mem.total] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "disallowed proof dependency {ax}"
