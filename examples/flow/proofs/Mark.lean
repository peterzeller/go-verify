import Generated.examples.flow.Mark
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- For i ≠ 0 the second store is at another position.
  case ensures3 =>
    go_mem_step
    refine (Classical.em (i = 0#64)).elim Or.inl (fun h => Or.inr ?_)
    have hi : i.toInt.toNat ≠ 0 := fun h0 =>
      h (GV.Automation.eqWordOfToInt requires.1 (by omega))
    subst store1_world_def store2_world_def
    simp only [World.write_heap, Slice.at, Prod.mk.injEq, true_and, Nat.add_right_cancel_iff,
      Nat.add_left_cancel_iff, hi, if_false, if_true, Mem.dec_enc]
  all_goals go_mem_close
