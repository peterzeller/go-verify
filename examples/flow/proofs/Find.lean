import Generated.examples.flow.Find
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The loop ends without a match: index is still -1.
  case ensures1 | ensures2 =>
    simp only [loop1_inv2, BitVec.reduceToInt, Int.reduceLE, false_implies, true_and, not_false_eq_true,
      true_or]
  all_goals go_mem_close
