import GoVerify

open GV

-- Two slices of one array overlap at (7,1). Shares are measured in quarters.
private def ledger : Ledger := ⟨fun _ => 4, fun _ => Nat.zero_lt_succ 3, fun _ => 0⟩
private def left : Shares := fun a => if a = (7,0) ∨ a = (7,1) then 2 else 0
private def right : Shares := fun a => if a = (7,1) ∨ a = (7,2) then 2 else 0
private def combined : Shares := fun a => left a + right a

example : Join ledger left right combined := by
  refine ⟨?_, fun _ => rfl⟩
  intro a
  simp [combined, ledger, left, right]
  split <;> split <;> omega

example : ¬ ∃ total, Join ledger (fun _ => 3) right total := by
  rintro ⟨total, valid, sum⟩
  have cap : total (7,1) ≤ 4 := valid (7,1)
  have excess : 3 + 2 = total (7,1) := sum (7,1)
  omega

example : ¬ Join ledger left right left := by
  intro h
  have impossible : 2 + 2 = (2 : Nat) := h.2 (7,1)
  contradiction

example : (word (2 ^ 64 - 1)).toInt < (word 0).toInt := by decide
example : (word (wordLimit - 1) + 1).toInt = -wordLimit := by decide
example : (word (wordLimit - 1)).toInt + 1 = wordLimit := by decide

-- These examples use the operational rules directly, without vc or verify.
-- A false guard cannot return even when the postcondition is trivial.
example (o : Calls) : ¬ Finishes o (.ret (.guard False ())) (.halt fun _ => True) := by
  intro run
  cases run with
  | done h _ => exact h

-- The left reader has a positive share but cannot write.
private def p : GV.Ref Word := ⟨7, false, 1⟩
example : safe (deref ⟨ledger,left⟩ p) := by simp [safe, setRef, deref, p, left, ledger, World.full]
example : ¬ safe (setRef ⟨ledger,left⟩ p 2) := by simp [safe, setRef, deref, p, left, ledger, World.full]
example (o : Calls) :
    Finishes o (.ret (setRef ⟨ledger,fun _ => 4⟩ p 2))
      (.halt fun q => q.contents = 2 ∧ q.sameView p) := by
  apply Finishes.done
  · simp [safe, setRef, deref, p, left, ledger, World.full]
  · simp [eval, setRef, GV.Ref.sameView]
