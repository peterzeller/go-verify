import Memory

open GV (Word Expr claim safe eval)
open GV.Mem

/-! Small programs over the typed heap. Field `X` is slot 0 and `Y` slot 1. -/

-- p.X = 1; q.X = 2. With p and q possibly the same object, q.X is 2.
def setBoth : Program (Ref Word × Ref Word) Unit where
  spec := {
    reads := fun _ a l => l = a.1.at 0 ∨ l = a.2.at 0
    writes := fun _ a l => l = a.1.at 0 ∨ l = a.2.at 0
    pre := fun _ a => .pure (decide (a.1.nil = false ∧ a.2.nil = false))
    post := fun _ a _ w' => .pure (decide (Mem.dec (w'.heap (a.2.at 0)) = (2 : Word))) }
  body _ a := .store (fun _ => .pure (a.1.at 0)) (fun _ => .pure (.bits 64 1))
    (.store (fun _ => .pure (a.2.at 0)) (fun _ => .pure (.bits 64 2)) (.ret fun _ => .pure ()))

theorem setBoth_ok : TotalCorrect setBoth := by
  apply total
  intro w a o _ hBorrow _
  refine ⟨trivial, fun _ => ?_⟩
  have hP : w.full (a.1.at 0) := hBorrow.2 _ (Or.inl rfl)
  have hQ : w.full (a.2.at 0) := hBorrow.2 _ (Or.inr rfl)
  refine ⟨trivial, trivial, hP, Or.inl (Or.inl rfl), trivial, trivial, hQ, Or.inl (Or.inr rfl), trivial, ?_⟩
  simp [setBoth, World.write, Mem.dec, claim, safe, eval]

-- The same body with only p in the write region cannot meet the frame:
-- the second store has no region to land in.
def setOne : Program (Ref Word × Ref Word) Unit :=
  { setBoth with spec := { setBoth.spec with writes := fun _ a l => l = a.1.at 0 } }

theorem setOne_vc_fails (w : World) (a : Ref Word × Ref Word) (o : Calls)
    (hDistinct : a.2.at 0 ≠ a.1.at 0) (hOld : a.2.id < w.next) :
    ¬ vc o (setOne.spec.writes w a) w w (setOne.body w a) (fun r w' => claim (setOne.spec.post w a r w')) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, hIn, _⟩ := h
  rcases hIn with hIn | hFresh
  · exact hDistinct hIn
  · exact absurd hOld (Nat.not_lt_of_le hFresh)

-- bump(r) writes only r.X. A caller keeps what it knew about r.Y.
def bumpSpec : Contract (Ref Word) Unit where
  reads := fun _ r l => l = r.at 0
  writes := fun _ r l => l = r.at 0
  pre := fun _ r => .pure (decide (r.nil = false))
  post := fun _ _ _ _ => .pure true

def keepY : Program (Ref Word) Unit where
  spec := {
    reads := fun _ r l => l = r.at 0 ∨ l = r.at 1
    writes := fun _ r l => l = r.at 0
    pre := fun _ r => .pure (decide (r.nil = false))
    post := fun w r _ w' => .test (w'.heap (r.at 1) = w.heap (r.at 1)) }
  body _ r := .call 7 bumpSpec (fun _ => .pure r) (fun _ => .ret fun _ => .pure ())
  deps o := Meets o 7 bumpSpec

theorem keepY_ok : TotalCorrect keepY := by
  apply total
  intro w r o hValid hBorrow hMeets
  refine ⟨trivial, fun hPre => ?_⟩
  have hNil : r.nil = false := by simpa [keepY, eval] using hPre
  refine ⟨trivial, hMeets, ⟨fun l hl => hBorrow.1 l (Or.inl hl), fun l hl => hBorrow.2 l hl⟩,
    ⟨trivial, by simpa [bumpSpec, eval] using hNil⟩, fun l hl => Or.inl hl, ?_⟩
  intro _ w' _ hFrame _
  refine ⟨trivial, ?_⟩
  obtain ⟨_, _, _, hO⟩ := hFrame
  -- The caller reads r.Y, so the object exists and the frame covers it.
  have hOld : (r.at 1).1 < w.next := World.held hValid (hBorrow.1 _ (Or.inr rfl))
  have hY : w'.heap (r.at 1) = w.heap (r.at 1) := (hO _ hOld).2 (by simp [bumpSpec, Ref.at])
  simp [keepY, claim, safe, eval, hY]

open Lean in
run_cmd do
  let mut axioms := #[]
  for name in [``GV.Mem.sound, ``GV.Mem.total, ``setBoth_ok, ``setOne_vc_fails, ``keepY_ok] do
    axioms := axioms ++ (← collectAxioms name)
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "disallowed proof dependency {ax}"
