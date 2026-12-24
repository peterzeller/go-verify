import Generated.examples.contents.Clamp
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The element at loop1_index still has its old value before the store.
  case if1_then.loop1.inv5 =>
    go_mem_step
    have same := loop1_inv6.2 loop1_state.snd.fst.toInt.toNat (by omega)
    apply BitVec.eq_of_toInt_eq
    rw [Automation.maxSigned, ← same, ← store1_world_def]
    simp only [World.write_heap, if_true, Mem.dec_enc]
    simp only [BitVec.toInt_zero]
    omega
  case if1_else.loop1.inv5 =>
    go_mem_step
    have same := loop1_inv6.2 loop1_state.snd.fst.toInt.toNat (by omega)
    apply BitVec.eq_of_toInt_eq
    rw [Automation.maxSigned, ← same]
    simp only [BitVec.toInt_zero]
    omega
  all_goals go_mem_close
