import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  intro h
  exact ⟨h, access 0 h⟩
