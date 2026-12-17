import Generated
open GV
set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  intro h
  have fits := Nat.lt_of_le_of_lt a.1.fits.1 a.1.fits.2.2.1
  refine ⟨⟨h,access 0 h⟩, ?_, ?_⟩
  · have one : (1:Int) ≤ a.1.size := by omega
    have share : 0 < w.own (a.1.id,a.1.offset) := access 0 h
    simp [Slice.get, one, share]
    <;> omega
  · intro m i _ lo hi x hx eq minOld _
    constructor
    · intro guard
      obtain ⟨idx, inc, next, bounds⟩ := index_step fits lo guard
      have read := access _ idx
      have access' : ∀ j, j < i.toInt.toNat+1 → 0 < w.own (a.1.id, a.1.offset + j) :=
        fun j hj => access _ (by omega)
      rw [inc, next]
      have safe := And.intro bounds.1 (And.intro bounds.2 access')
      refine ⟨⟨by omega,idx,read⟩, ?_, ?_⟩
      · intro lt
        refine ⟨⟨by omega,idx,read⟩, ⟨⟨fun _ _ => ⟨safe, fun _ _ _ => safe⟩,
          ⟨by omega,bounds.2⟩, ⟨_,Nat.lt_succ_self _,rfl⟩, ?_⟩, by omega⟩, by omega⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Int.le_trans (Int.le_of_lt lt) (minOld j h)
        · exact Int.le_refl _
      · intro le
        refine ⟨⟨⟨fun _ _ => ⟨safe, fun _ _ _ => safe⟩,
          ⟨by omega,bounds.2⟩, ⟨x,by omega,eq⟩, ?_⟩, by omega⟩, by omega⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact minOld j h
        · exact le
    · intro done
      have done' : i.toInt.toNat = a.1.size := by omega
      rw [done'] at hx minOld
      refine ⟨⟨⟨access, fun _ _ _ => access⟩, fun _ _ _ _ => access⟩,
        ⟨⟨x,hx,eq⟩, minOld⟩, ?_⟩
      intro P
      by_cases hp : P m
      · exact Or.inr hp
      · exact Or.inl ⟨x,hx,by rwa [eq]⟩
