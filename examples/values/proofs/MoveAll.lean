import Generated.examples.values.MoveAll
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The store moves the X field of position loop1_index; every other
  -- position keeps its values.
  case loop1.inv3 =>
    go_mem_step
    all_goals
      obtain ⟨⟨hlt, hge⟩, hy⟩ := loop1_inv3.2 i fact
      subst store1_world_def
      by_cases h : i = loop1_index
      · subst h
        simp only [World.write_heap, if_true, Mem.dec_enc]
        first
          | exact hy
          | exact Or.inl (by omega)
          | exact Or.inr (by rw [hge.resolve_left (by omega)])
      · simp only [World.write_heap, Slice.at, Prod.mk.injEq, true_and, Nat.add_left_cancel_iff, h, if_false]
        first
          | exact hy
          | (rcases hlt with hlt | hlt <;> first | exact Or.inl (by omega) | exact Or.inr hlt)
          | (rcases hge with hge | hge <;> first | exact Or.inl (by omega) | exact Or.inr hge)
  -- At the exit every position is below loop1_index.
  case ensures1 =>
    go_mem_step
    all_goals
      obtain ⟨⟨hlt, -⟩, hy⟩ := loop1_inv3.2 i fact
      first | exact hy | exact hlt.resolve_left (by omega)
  all_goals go_mem_close
