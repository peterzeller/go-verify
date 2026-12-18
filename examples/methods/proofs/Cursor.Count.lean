import Generated.examples.methods.Cursor_2eCount
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_auto program
