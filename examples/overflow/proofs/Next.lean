import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  by_cases h : a.1 = 2147483647#32
  · rw [h]
    decide
  · simp [h]
