import Generated.specKey
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  all_goals
    rename_i space
    rcases space with empty | fits
    · contradiction
    · omega
