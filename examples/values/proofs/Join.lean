import Generated
open GV.Data

theorem verified : TotalCorrect program := by
  verify_values program
  rename_i w a valid sizes
  rw [GV.signed_word sizes.1, GV.signed_word sizes.2]
  have h := sizes.2
  rw [Int.bmod_eq_self_of_le (by omega) (by omega)]
  omega
