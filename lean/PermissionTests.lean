import GoVerify

open GV

-- Two slices of one array overlap at (7,1). Shares are measured in quarters.
private def ledger : Ledger := ⟨fun _ => 4, fun _ => Nat.zero_lt_succ 3, fun _ => 0⟩
private def left : Shares := fun a => if a = (7,0) ∨ a = (7,1) then 2 else 0
private def right : Shares := fun a => if a = (7,1) ∨ a = (7,2) then 2 else 0
private def both : Shares := fun a => left a + right a

example : Join ledger left right both := by
  refine ⟨?_, fun _ => rfl⟩
  intro a
  simp [both, ledger, left, right]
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

example : (word 4294967295).toInt < (word 0).toInt := by decide
example : (word 2147483647 + 1).toInt = -2147483648 := by decide
example : (word 2147483647).toInt + 1 = 2147483648 := by decide
