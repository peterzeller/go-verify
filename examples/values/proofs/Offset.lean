import Generated.examples.values.Offset
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_auto program
