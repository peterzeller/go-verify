import Generated.parser_2eeat_40functional
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  all_goals go_mem_fact
  -- For open goals, state the key facts with have, then run go-verify check.
