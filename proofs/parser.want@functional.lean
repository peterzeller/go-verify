import Generated.parser_2ewant_40functional
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  all_goals try go_mem_fact
  -- A mismatch contradicts the required text and the result of eat.
  contradiction
