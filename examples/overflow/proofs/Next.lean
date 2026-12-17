import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  repeat' first | constructor | intro h; rw [h]; rfl
