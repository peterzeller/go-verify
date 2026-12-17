import Generated
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  intro h
  refine ⟨⟨h, access 0 h⟩, ⟨⟨h, access 0 h⟩, access⟩, ?_⟩
  intro P
  by_cases hp : P (a.1.get 0)
  · exact Or.inr hp
  · exact Or.inl ⟨0,h,hp⟩
