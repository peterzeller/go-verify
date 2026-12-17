import Generated
open GV
set_option maxHeartbeats 1500000
private theorem prefixSize {n : Nat} (h : n < 2147483648) :
    (maxWord (1#32) (word n)).toInt = (↑(max 1 n) : Int) := by
  have : (1#32).toInt = 1 := by decide
  unfold maxWord
  split
  · rw [signed_word h] at *
    omega
  · rename_i hn
    rw [signed_word h] at hn
    simp
    omega
theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  intro h
  have fits := Nat.lt_of_le_of_lt a.1.fits.1 a.1.fits.2.2.1
  refine ⟨⟨h,access 0 h⟩, ?_, ?_⟩
  · have one : (1:Int) ≤ a.1.size := by omega
    have share : 0 < w.own (a.1.id,a.1.offset) := access 0 h
    simp [maxWord, Slice.get, one, share]
    <;> omega
  · intro n m _ le x hx eq minOld _
    have old := prefixSize (n:=n) (by omega)
    simp only [old,Int.toNat_ofNat] at hx minOld
    constructor
    · intro idx
      have inc := prefixSize (n:=n+1) (by omega)
      have newSize : max 1 (n+1) = n+1 := by omega
      have access' : ∀ j, j < n+1 → 0 < w.own (a.1.id, a.1.offset + j) :=
        fun j hj => access _ (by omega)
      have safe : 0 ≤ (↑(n+1) : Int) ∧ (↑(n+1) : Int) ≤ ↑a.1.size ∧
          ∀ j, j < n+1 → 0 < w.own (a.1.id, a.1.offset + j) :=
        ⟨by omega, by omega, access'⟩
      simp only [inc,newSize,Int.toNat_ofNat,signed_word (n:=n) (by omega)]
      refine ⟨⟨by omega,idx,access _ idx⟩, ?_, ?_⟩
      · intro lt
        refine ⟨⟨⟨fun _ => ⟨safe, fun _ _ _ => safe⟩,
          by omega, ⟨n,by omega,rfl⟩, ?_⟩, by omega⟩, by omega⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Int.le_trans (Int.le_of_lt lt) (minOld j (by omega))
        · exact Int.le_refl _
      · intro le
        refine ⟨⟨⟨fun _ => ⟨safe, fun _ _ _ => safe⟩,
          by omega, ⟨x,by omega,eq⟩, ?_⟩, by omega⟩, by omega⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact minOld j (by omega)
        · exact le
    · intro done
      rw [show max 1 n = a.1.size by omega] at hx minOld
      exact ⟨⟨access, fun _ _ _ => access⟩, ⟨x,hx,eq⟩, minOld⟩
