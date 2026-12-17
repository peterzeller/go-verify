import Generated
open GV.Data

theorem verified : TotalCorrect program := by
  verify_values program
  intro h
  apply Nat.pos_of_ne_zero
  intro empty
  rw [empty, GV.word_zero] at h
  contradiction
