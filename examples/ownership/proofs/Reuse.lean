import Generated.examples.ownership.Reuse
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  case ensures3 =>
    go_mem_step
    case left.right => exact (Push1_ens4.1 0 (by omega)).1.2
    case right =>
      rw [Push1_ens4.2 0 (by omega)]
      go_mem_value
  case owned =>
    go_mem_step
    refine Slice.owned_of_preserved ?_ Push1_preserved ?_ Push1_frame ?_ (by omega)
    · subst store1_world_def
      refine Or.inr ⟨by simp (disch := omega) only [freshSlice_id, Nat.le_refl], fun i hi => ?_⟩
      simp (disch := omega) only [World.write_full, World.alloc_full, freshSlice_at, freshSlice_capacity, if_true] at hi ⊢
    · subst store1_world_def
      simp only [World.write_next, World.alloc_next]
      omega
    · subst store1_world_def
      exact valid_write _ _ (valid_alloc _ valid)
  all_goals go_mem_close
