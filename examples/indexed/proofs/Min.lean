import Generated.examples.indexed.Min
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The minimum is an element: every property of all elements holds for it.
  case ensures3 =>
    go_mem_step
    refine (Classical.em _).elim Or.inl (fun h => Or.inr ?_)
    have all : ∀ i, i < xs.size → x (Mem.dec (loop1_world.heap (xs.at i))) :=
      fun i hi => Classical.not_not.mp fun no => h ⟨i, hi, no⟩
    obtain ⟨j, hj, hv⟩ := loop1_inv3.2
    rw [← hv]
    exact all j (by omega)
  all_goals go_mem_close
