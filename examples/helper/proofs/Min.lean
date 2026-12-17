import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i v o s fits heap sz access deps
  intro nonempty
  refine ⟨⟨nonempty, access 0 nonempty⟩, ?initial, ?loop⟩
  case initial =>
    have one := List.take_succ_eq_append_getElem nonempty
    simp [one, atIndex, List.getElem?_eq_getElem nonempty]
    omega
  case loop =>
    intro t _ lower upper x hx eq minOld _
    constructor
    · intro guard
      obtain ⟨idx, inc, next, bounds⟩ := index_step fits lower guard
      have read := access _ idx
      rw [inc, next, List.take_succ_eq_append_getElem idx]
      simp only [atIndex, List.getElem?_eq_getElem idx, Option.getD_some, List.mem_append, List.mem_singleton]
      refine ⟨⟨by omega,idx,read⟩, deps, ?call⟩
      intro r member leOld leNew
      simp [args, put] at member leOld leNew
      refine ⟨⟨⟨fun _ _ => ⟨bounds, fun _ _ _ => bounds⟩, ⟨by omega, by omega⟩,
        ?occurs, ?minimal⟩, by omega⟩, by omega⟩
      case occurs =>
        rcases member with h | h
        · exact ⟨x,Or.inl hx,eq.trans h.symm⟩
        · exact ⟨_,Or.inr rfl,h.symm⟩
      case minimal =>
        intro y hy
        rcases hy with hy | rfl
        · exact Int.le_trans leOld (minOld y hy)
        · exact leNew
    · intro done
      rw [List.take_of_length_le (prefix_complete done)] at hx minOld
      exact ⟨⟨⟨x,hx,eq⟩,minOld⟩,access⟩
