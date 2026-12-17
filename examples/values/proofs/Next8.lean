import Generated
open GV.Data

theorem verified : TotalCorrect program := by
  verify_values program
  intro h
  rw [h]
  rfl
