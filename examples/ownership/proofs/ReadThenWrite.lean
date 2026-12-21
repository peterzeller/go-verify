import Generated.examples.ownership.ReadThenWrite
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- First reads back the value just stored in the new slice.
  case ensures1 =>
    rw [First1_post.2, ← store1_world_def]
    simp (disch := omega) only [World.write_heap, freshSlice_at, if_true, Mem.dec_enc]
  all_goals go_mem_close
