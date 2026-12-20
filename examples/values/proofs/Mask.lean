import Generated.examples.values.Mask
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  -- For open goals, state the key facts with have, then run go-verify check.
