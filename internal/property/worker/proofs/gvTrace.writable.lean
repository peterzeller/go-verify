import Generated.internal.property.worker.gvTrace_2ewritable
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  -- For open goals, state the key facts with have, then run go-verify check.
