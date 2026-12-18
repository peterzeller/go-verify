import Generated.examples.external.PrefixLength
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_auto program
