import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  case read =>
    rename_i access h
    exact ⟨h, access 0 h⟩
  case contract =>
    rename_i access h
    exact ⟨h, access 0 h⟩
  case resources => assumption
