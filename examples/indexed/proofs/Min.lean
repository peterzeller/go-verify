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
    have all : ∀ i, i < xs.size → x (Mem.dec (world.heap (xs.at i))) := Classical.not_not.mp h
    obtain ⟨j, hj, hv⟩ := loop1_inv3.2
    have keep : (Mem.dec (loop1_world.heap (xs.at j)) : BitVec 64) = Mem.dec (world.heap (xs.at j)) := by
      go_mem_value
    rw [← hv, keep]
    exact all j (by omega)
  all_goals go_mem_close
