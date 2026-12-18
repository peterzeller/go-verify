import Generated
open GV

-- This worker helper uses the implicit safety and termination contract.
theorem verified : TotalCorrect program := by
  go_auto program
