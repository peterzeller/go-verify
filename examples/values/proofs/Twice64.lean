import Generated
open GV.Data

theorem verified : TotalCorrect program := by
  verify_values program
  exact BitVec.mul_two
