import Generated.parser_2eeat
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_auto program
