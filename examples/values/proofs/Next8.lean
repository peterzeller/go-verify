import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  rename_i w a o valid access deps
  by_cases h : a.1 = 127#8
  · exact Or.inr (by rw [h]; rfl)
  · exact Or.inl h
