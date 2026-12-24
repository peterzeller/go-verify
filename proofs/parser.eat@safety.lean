import Generated.parser_2eeat_40safety
open GV
open GV.Mem

set_option maxHeartbeats 1500000 in
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals go_mem_close
