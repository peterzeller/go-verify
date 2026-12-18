import Generated.examples.ownership.ReadThenWrite
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_auto program
  -- For open goals, state the key facts with have, then run go-verify check.
