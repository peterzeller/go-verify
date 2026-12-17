import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i v o s fits heap sz access deps
  intro h
  refine ⟨⟨h,access 0 h⟩, ⟨⟨h,access 0 h⟩, ?inherit⟩, access⟩
  case inherit =>
    intro P all
    simp [atIndex, List.getElem?_eq_getElem h]
    exact all _ (List.getElem_mem h)
