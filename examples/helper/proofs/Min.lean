import Generated.examples.helper.Min
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- smaller writes nothing, so the elements keep their values across the
  -- call. Its result is either the old minimum or the new element.
  case loop1.inv3 =>
    go_mem_step
    rcases smaller1_ens1 with h | h
    · obtain ⟨j, hj, hv⟩ := loop1_inv3.2
      refine ⟨j, by omega, ?_⟩
      rw [Frame.dec_held smaller1_frame loop1_valid (loop1_inv3.1.2.2 j hj) not_false, hv, h]
    · refine ⟨_, Nat.lt_succ_self _, ?_⟩
      rw [Frame.dec_held smaller1_frame loop1_valid (by go_mem_access) not_false, h]
  -- The result is at most the old minimum and the new element.
  case loop1.inv4 =>
    go_mem_step
    all_goals rw [Frame.dec_held smaller1_frame loop1_valid (by go_mem_access) not_false]
    case right => have := loop1_inv4.2 i fact; omega
    exact smaller1_ens3
  all_goals go_mem_close
