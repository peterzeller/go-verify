import Generated.scanTokens
open GV
open GV.Mem

set_option maxHeartbeats 3000000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals go_mem_close
