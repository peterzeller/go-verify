import Generated.examples.allocation.Collect
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The buffer is new storage: it stays owned when the append writes in place.
  case append1_room.loop1.inv2 =>
    subst store1_world_def
    rcases loop1_inv2 with hn | ⟨hle, hfull⟩
    · have := loop1_state.fst.fits.2.2 hn; omega
    · exact Or.inr ⟨hle, fun i hi => World.write_keeps_full (hfull i hi)⟩
  -- The input existed before the call and the buffer did not, so the
  -- appended slot is never a position of the input.
  case append1_room.loop1.inv4 =>
    have old : xs.id < world.next := World.held valid (l := xs.at 0) (by go_mem_access)
    have new : world.next ≤ loop1_state.fst.id := by
      rcases loop1_inv2 with hn | ⟨hle, _⟩
      · have := loop1_state.fst.fits.2.2 hn; omega
      · exact hle
    go_mem_step
    all_goals
      subst store1_world_def
      simp (disch := omega) only [World.write_heap, Slice.at, Prod.mk.injEq, Nat.add_left_cancel_iff,
        Nat.ne_of_lt (Nat.lt_of_lt_of_le old new), false_and, if_false, Nat.ne_of_lt fact, if_true, Mem.dec_enc]
    case right => simpa only [Slice.at] using loop1_inv4.2 i fact
  case append1_grow.loop1.inv4 =>
    have old : xs.id < loop1_world.next := World.held loop1_valid (l := xs.at 0) (by go_mem_access)
    go_mem_step
    all_goals
      simp (disch := omega) only [Nat.ne_of_lt old, if_false]
    all_goals go_mem_access
  all_goals go_mem_close
