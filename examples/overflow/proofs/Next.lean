import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  by_cases h : a.1 = 9223372036854775807#64
  · rw [h]
    decide
  · simp [h]
