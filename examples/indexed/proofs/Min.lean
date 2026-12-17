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
      unfold View.fits at fits
      have idx : (t 3).toInt.toNat < v.xs.length := by omega
      have inc : ((t 3).toInt + 1).bmod 4294967296 = (t 3).toInt + 1 :=
        Int.bmod_eq_self_of_le (by omega) (by omega)
      have next : ((t 3).toInt + 1).toNat = (t 3).toInt.toNat + 1 := by omega
      have read := access _ idx
      rw [inc, next, List.take_succ_eq_append_getElem idx]
      simp only [atIndex, List.getElem?_eq_getElem idx, Option.getD_some, List.mem_append, List.mem_singleton]
      have bounds : 0 ≤ (t 3).toInt + 1 ∧ (t 3).toInt + 1 ≤ (v.xs.length : Int) := by omega
      refine ⟨⟨by omega,idx,read⟩, ?smaller, ?keep⟩
      case smaller =>
        intro h
        refine ⟨⟨by omega,idx,read⟩, ⟨⟨fun _ _ => ⟨bounds, fun _ _ _ => bounds⟩,
          ⟨by omega, by omega⟩, ⟨_, Or.inr rfl, rfl⟩, ?_⟩, by omega⟩, by omega⟩
        intro y hy
        rcases hy with hy | rfl
        · exact Int.le_trans (Int.le_of_lt h) (minOld y hy)
        · exact Int.le_refl _
      case keep =>
        intro h
        refine ⟨⟨⟨fun _ _ => ⟨bounds, fun _ _ _ => bounds⟩, ⟨by omega, by omega⟩,
          ⟨x, Or.inl hx, eq⟩, ?_⟩, by omega⟩, by omega⟩
        intro y hy
        rcases hy with hy | rfl
        · exact minOld y hy
        · exact h
    · intro done
      rw [List.take_of_length_le (show v.xs.length ≤ (t 3).toInt.toNat by omega)] at hx minOld
      refine ⟨⟨⟨⟨x,hx,eq⟩,minOld⟩, ?inherit⟩,access⟩
      case inherit =>
        intro P all
        exact BitVec.eq_of_toInt_eq eq ▸ all x hx
