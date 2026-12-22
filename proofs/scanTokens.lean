import Generated.scanTokens
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The loop stops after appending the EOF token, which is then the last one.
  case if1_else.if2_else.if4_then.ensures4 =>
    go_mem_step
    have hLast : ((appendToken_functional2.size : Int) - 1).toNat =
        loop1_state.snd.fst.fst.size := by omega
    rw [hLast, appendToken_functional2_ens2.2]
    exact if4
  all_goals go_mem_close
