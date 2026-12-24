import Generated.parser_2eeat_40safety
open GV
open GV.Mem

-- An in-bounds index distinct from the final index leaves room to pop.
private theorem beforeLast {i n : Int} (bound : i < n)
    (different : i.toNat ≠ (n - 1).toNat) : i < n - 1 := by
  apply Classical.byContradiction
  intro h
  exact different (congrArg Int.toNat (by omega))

set_option maxHeartbeats 1500000 in
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals go_mem_close
