import Generated.roundTrip
open GV
open GV.Mem

set_option maxHeartbeats 12000000

-- Encoded text is valid input, so `Decode` returns no error.
set_option hygiene false in
macro "decodes" : tactic => `(tactic| (
  subst Encode1_ens1
  go_mem_words at Decode1_ens3
  go_mem_words at Decode1_ens7
  go_mem_words at Encode1_ens2
  have ok : Decode1.snd.fst.isNone = true := by
    rcases Decode1_ens7.2 with (odd | ⟨x, small, bad⟩) | ok
    · go_mem_close
    · exfalso
      go_mem_words at bad
      have kept : Decode1_world.heap (tmp.at x) = Encode1_world.heap (tmp.at x) := by go_mem_close
      rw [kept] at bad
      obtain ⟨i, rfl | rfl⟩ : ∃ i, x = 2 * i ∨ x = 2 * i + 1 := ⟨x / 2, by omega⟩
      · rw [(Encode1_ens2.2 i (by omega)).1] at bad
        revert bad
        go_mem_byte
      · rw [(Encode1_ens2.2 i (by omega)).2] at bad
        revert bad
        go_mem_byte
    · exact ok
  have count : Decode1.fst = word src.size := by simpa [ok] using Decode1_ens3.2))

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  case ensures1 => decodes; exact count
  case ensures2 => decodes; exact ok
  case ensures3 =>
    decodes
    go_mem_words
    refine ⟨by go_mem_close, fun i small => ?_⟩
    rw [count] at Decode1_ens4
    go_mem_words at Decode1_ens4
    have bytes := (Decode1_ens4.2 i small).2
    have high : Decode1_world.heap (tmp.at (2 * i)) = Encode1_world.heap (tmp.at (2 * i)) := by go_mem_close
    have low : Decode1_world.heap (tmp.at (2 * i + 1)) = Encode1_world.heap (tmp.at (2 * i + 1)) := by go_mem_close
    have source : Decode1_world.heap (src.at i) = Encode1_world.heap (src.at i) := by go_mem_close
    go_mem_words at bytes
    rw [high, low, (Encode1_ens2.2 i small).1, (Encode1_ens2.2 i small).2] at bytes
    rw [bytes, source]
    go_mem_byte
  all_goals go_mem_close
