import Generated.examples.pointers.Counter_2eOrNew
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals go_mem_close
