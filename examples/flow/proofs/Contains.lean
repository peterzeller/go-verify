import Generated.examples.flow.Contains
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- A match is in range: Find's index is the witness.
  case ensures1 =>
    refine ⟨fun _ i hi => by go_mem_access, ?_⟩
    rcases Find1_ens1.2 with h | ⟨hr, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, by omega, hv⟩
  all_goals go_mem_close
