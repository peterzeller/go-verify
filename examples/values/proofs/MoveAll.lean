import Generated
open GV
set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  have fits := Nat.lt_of_le_of_lt a.1.fits.1 a.1.fits.2.2.1
  have read : ∀ i, i < a.1.size → 0 < w.own (a.1.id, a.1.offset+i) :=
    fun i hi => (access i hi).1
  constructor
  · simp (config := {contextual := true}) (disch := omega) [Slice.sameView, signed_word, read]
  · intro j s _ _ le same inv _
    obtain ⟨len, id, off, cap, nil⟩ := same
    simp (config := {contextual := true}) (disch := omega)
      [Slice.sameView, len,id,off,cap,nil,signed_word,read] at inv ⊢
    constructor
    · intro hj
      refine ⟨(access j hj).2, ⟨⟨by omega, ?_⟩, by omega⟩, by omega⟩
      intro x hx
      obtain ⟨⟨before, after⟩, y⟩ := inv x hx
      by_cases eq : j = x
      · subst x
        have bounds := s.fits.1
        have fits' := s.fits.2.1
        have atJ : a.1.offset + j < s.backing.length := by omega
        rw [List.getElem?_set_self atJ]
        exact ⟨⟨Or.inr (congrArg (· + a.2.1) (after.resolve_left (by omega))), Or.inl (by omega)⟩, y⟩
      · rw [List.getElem?_set_ne (show a.1.offset + j ≠ a.1.offset + x by omega)]
        exact ⟨⟨before.imp_left (by omega), after.imp_left (by omega)⟩, y⟩
    · intro done x hx
      have h := inv x hx
      exact ⟨h.1.1.resolve_left (by omega), h.2⟩
