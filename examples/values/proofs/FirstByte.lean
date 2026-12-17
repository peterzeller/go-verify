import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  intro h
  apply Nat.pos_of_ne_zero
  intro empty
  rw [empty, GV.word_zero] at h
  contradiction
