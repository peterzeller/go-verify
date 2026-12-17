import Generated
open GV

private theorem prefixSize {n : Nat} (h : n < 2147483648) :
    (if 1 < (word n).toInt then word n else 1#32).toInt = (↑(max 1 n) : Int) := by
  split
  · rw [signed_word h] at *
    omega
  · rename_i hn
    rw [signed_word h] at hn
    simp
    omega

private theorem restrictPrefix {xs : List Word} {n : Nat} {m : Int}
    (h : ∀ y ∈ xs.take (max 1 n), m ≤ y.toInt) :
    ∀ y ∈ xs.take n, m ≤ y.toInt := by
  intro y hy
  apply h
  exact List.mem_of_mem_take (i := n) (by rwa [List.take_take, Nat.min_eq_left (by omega)])

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i v o s fits heap sz access deps
  intro nonempty
  refine ⟨⟨nonempty,access 0 nonempty⟩, ?initial, ?loop⟩
  case initial =>
    have one := List.take_succ_eq_append_getElem nonempty
    simp [one, atIndex, List.getElem?_eq_getElem nonempty]
    omega
  case loop =>
    intro n t nle _ _ _ x hx eq minOld
    unfold View.fits at fits
    have old := prefixSize (n:=n) (by omega)
    simp only [old,Int.toNat_ofNat] at hx minOld
    constructor
    · intro idx
      have inc := prefixSize (n:=n+1) (by omega)
      have newSize : max 1 (n+1) = n+1 := by omega
      simp only [inc,newSize,Int.toNat_ofNat,List.getElem?_eq_getElem idx,Option.getD_some]
      have bounds : 0 ≤ (↑(n+1) : Int) ∧ (↑(n+1) : Int) ≤ ↑v.xs.length := by omega
      have prev := restrictPrefix minOld
      have member : x ∈ v.xs.take (n+1) := by
        exact List.mem_of_mem_take (i := max 1 n) (by rwa [List.take_take, Nat.min_eq_left (by omega)])
      refine ⟨access n idx, ?smaller, ?keep⟩
      case smaller =>
        intro h
        refine ⟨idx, ⟨bounds, fun _ _ _ => bounds⟩, ?_, ?_⟩
        · exact ⟨v.xs[n], by rw [List.take_succ_eq_append_getElem idx, List.mem_append]; exact Or.inr (by simp), rfl⟩
        · rw [List.take_succ_eq_append_getElem idx]
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact Int.le_trans (Int.le_of_lt h) (prev y hy)
          · exact Int.le_refl _
      case keep =>
        intro h
        refine ⟨idx, ⟨bounds, fun _ _ _ => bounds⟩, ⟨x,member,eq⟩, ?_⟩
        rw [List.take_succ_eq_append_getElem idx]
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact prev y hy
        · exact h
    · intro done
      rw [List.take_of_length_le (show v.xs.length ≤ max 1 n by omega)] at hx minOld
      exact ⟨⟨⟨x,hx,eq⟩,minOld⟩,access⟩
