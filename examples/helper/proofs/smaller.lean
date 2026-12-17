import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  exact Int.le_of_lt
