import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  rename_i w a o valid sizes deps
  rw [GV.signed_word sizes.1, GV.signed_word sizes.2]
  have h := sizes.2
  rw [Int.bmod_eq_self_of_le (by omega) (by omega)]
  omega
