import GoVerify

open GV

-- Two slices of one array overlap at (7, 1). Shares are measured in quarters.
private def ledger : Ledger := ⟨fun _ => 4, fun _ => Nat.zero_lt_succ 3, fun _ => 0⟩
private def left : Shares := fun a => if a = (7, 0) ∨ a = (7, 1) then 2 else 0
private def right : Shares := fun a => if a = (7, 1) ∨ a = (7, 2) then 2 else 0
private def combined : Shares := fun a => left a + right a

example : Join ledger left right combined := by
  have hValid : Valid ledger combined := by
    intro a
    have hLeft : left a ≤ 2 := by simp [left, apply_ite (· ≤ 2)]
    have hRight : right a ≤ 2 := by simp [right, apply_ite (· ≤ 2)]
    exact Nat.add_le_add hLeft hRight
  exact ⟨hValid, fun _ => rfl⟩

example : ¬ ∃ total, Join ledger (fun _ => 3) right total := by
  rintro ⟨total, hValid, hSum⟩
  have hCapacity : total (7, 1) ≤ 4 := hValid (7, 1)
  have hExcess : 3 + 2 = total (7, 1) := hSum (7, 1)
  omega

example : ¬ Join ledger left right left := by
  intro hJoin
  have hImpossible : 2 + 2 = (2 : Nat) := hJoin.2 (7, 1)
  contradiction

example : (word (2 ^ 64 - 1)).toInt < (word 0).toInt := by decide
example : (word (wordLimit - 1) + 1).toInt = -wordLimit := by decide
example : (word (wordLimit - 1)).toInt + 1 = wordLimit := by decide

-- Exercise the operational rules directly, without vc or verify.
example (o : Calls) (k : Stack α) : ¬ Finishes o .reject k := by
  intro hRun
  cases hRun

example (o : Calls) : ¬ Finishes o (.ret (.guard False ())) (.halt fun _ => True) := by
  intro hRun
  cases hRun with
  | done hSafe _ => exact hSafe

private def p : GV.Ref Word := ⟨7, false, 1⟩

example : safe (deref ⟨ledger, left⟩ p) := by simp [safe, deref, p, left]

example : ¬ safe (setRef ⟨ledger, left⟩ p 2) := by
  simp [safe, setRef, p, left, ledger, World.full]

example (o : Calls) :
    Finishes o (.ret (setRef ⟨ledger, fun _ => 4⟩ p 2))
      (.halt fun q => q.contents = 2 ∧ q.sameView p) := by
  let update := setRef ⟨ledger, fun _ => 4⟩ p 2
  have hSafe : safe update := by simp [update, safe, setRef, p, ledger, World.full]
  have hPost : (eval update).contents = 2 ∧ (eval update).sameView p := by
    simp [update, eval, setRef, GV.Ref.sameView]
  exact .done hSafe hPost
