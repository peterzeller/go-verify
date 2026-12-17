import Generated
open GV
set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  intro positive n le start _
  have bound := Nat.lt_of_le_of_lt (Nat.le_trans le a.1.fits.1) a.1.fits.2.2.1
  have signed := signed_word bound
  rw [start] at signed
  have zero : n = 0 := by simp at signed; omega
  subst n
  constructor
  · intro _
    refine ⟨⟨by decide, positive, access 0 positive⟩, access, ?_⟩
    intro P
    by_cases h : P (a.1.get 0)
    · exact Or.inr h
    · exact Or.inl ⟨0,positive,h⟩
  · intro done
    omega
