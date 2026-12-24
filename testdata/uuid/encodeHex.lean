import Generated.encodeHex
open GV
open GV.Mem

set_option maxHeartbeats 12000000

-- Later calls and separators keep the digits that call `w` wrote: byte `b`
-- of the source at position `d` of the text.
set_option hygiene false in
macro "digits" w:ident text:term ", " b:term ", " d:term : tactic => `(tactic| (
  have text := $text
  have source : hex_Encode5_world.heap (uuid.at $b) = World.heap $w (uuid.at $b) := by go_mem_close
  have high : hex_Encode5_world.heap (dst.at $d) = World.heap $w (dst.at $d) := by go_mem_close
  have low : hex_Encode5_world.heap (dst.at ($d + 1)) = World.heap $w (dst.at ($d + 1)) := by go_mem_close
  simp (disch := omega) only [if_pos, if_neg, Int.toNat_natCast]
  go_mem_words at text
  rw [source]
  refine ⟨Eq.trans (congrArg Mem.dec ?_) text.1, Eq.trans (congrArg Mem.dec ?_) text.2⟩
  · exact (congrArg (fun k => hex_Encode5_world.heap (dst.at k)) (by omega)).trans high
  · exact (congrArg (fun k => hex_Encode5_world.heap (dst.at k)) (by omega)).trans low))

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- Each call writes the digits of its own part of the source.
  case ensures6 =>
    go_mem_defs
    go_mem_words
    refine ⟨by go_mem_close, fun i small => ?_⟩
    have parts : i < 4 ∨ (∃ j, i = 4 + j ∧ j < 2) ∨ (∃ j, i = 6 + j ∧ j < 2) ∨
        (∃ j, i = 8 + j ∧ j < 2) ∨ (∃ j, i = 10 + j ∧ j < 6) := by
      have : i < 4 ∨ (4 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 10) ∨ (10 ≤ i ∧ i < 16) := by omega
      rcases this with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨i - 4, by omega⟩)
      · exact .inr (.inr (.inl ⟨i - 6, by omega⟩))
      · exact .inr (.inr (.inr (.inl ⟨i - 8, by omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨i - 10, by omega⟩)))
    rcases parts with h | ⟨j, rfl, h⟩ | ⟨j, rfl, h⟩ | ⟨j, rfl, h⟩ | ⟨j, rfl, h⟩
    · digits hex_Encode1_world (hex_Encode1_ens2.2 i h), i, 2 * i
    · digits hex_Encode2_world (hex_Encode2_ens2.2 j h), 4 + j, 9 + 2 * j
    · digits hex_Encode3_world (hex_Encode3_ens2.2 j h), 6 + j, 14 + 2 * j
    · digits hex_Encode4_world (hex_Encode4_ens2.2 j h), 8 + j, 19 + 2 * j
    · digits hex_Encode5_world (hex_Encode5_ens2.2 j (by omega)), 10 + j, 24 + 2 * j
  all_goals go_mem_close
