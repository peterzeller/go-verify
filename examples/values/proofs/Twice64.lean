import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  exact BitVec.mul_two
