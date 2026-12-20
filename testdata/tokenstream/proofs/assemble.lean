import Generated.assemble
open GV

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  apply GV.verify
  intro w args o valid access deps
  simp only [program, GV.rangeLoop, GV.vc, GV.Inv] at access deps ⊢
  try simp only [deps, true_and, and_true]
  clear deps
  try simp only [go_helpers, GV.claim_both]
  go_expressions access
  all_goals try simp [GV.Slice.sameView, GV.Dict.sameView, GV.Ref.sameView,
    GV.Slice.get, GV.Slice.afterAppend, GV.Automation.defaultSlice,
    GV.Automation.maxSigned, GV.Automation.toNatMax, -Prod.forall]
  intro hBound hEOF j p hProgress hOwner hLength hAccess hPrefix _
  have hSize : p.1.1.size = j :=
    (Automation.wordInj (Nat.lt_of_le_of_lt p.1.1.fits.1 p.1.1.fits.2.2.1) (by omega)).mp hLength
  have hPrivateInput : ¬ (p.1.1.fresh = false ∧ p.1.1.capacity ≠ 0) := by
    rintro ⟨hShared, hSlots⟩
    exact hOwner.elim (fun h => by simp [h] at hShared) hSlots
  have hLoan : ∀ i, i < p.1.1.capacity →
      0 < (w.forSlice p.1.1.fresh).own (p.1.1.id, p.1.1.offset + i) ∧
      (w.forSlice p.1.1.fresh).own (p.1.1.id, p.1.1.offset + i) =
        w.ledger.capacity (p.1.1.id, p.1.1.offset + i) := by
    intro i hi
    rw [Automation.ownerShare hOwner (by omega)]
    exact ⟨w.ledger.positive _, rfl⟩
  have hRoom : (p.1.1.size : Int) < 16777216 := by omega
  constructor
  · intro hMore
    refine ⟨?_, hLoan, Or.inl hRoom, ?_⟩
    · rw [signed_word (by omega), Int.toNat_natCast]
      exact ⟨by omega, hMore, access j hMore⟩
    intro r hLen _ _ hLast _ _ _ hKeep hPrivate hFrame _ _ _ _ _
    have hNew : r.1.fresh = true ∨ r.1.capacity = 0 := hPrivate.resolve_left hPrivateInput
    have hExtended : r.1.size = j + 1 := by
      have hWord : word r.1.size = word (j + 1) := by
        rw [Automation.wordSucc, hLen, hFrame, hSize]
      exact (Automation.wordInj (Nat.lt_of_le_of_lt r.1.fits.1 r.1.fits.2.2.1) (by omega)).mp hWord
    have hProgress' : j + 1 ≤ args.1.size := hMore
    have hRemaining : (j : Int) + 1 ≤ args.1.size := by omega
    have hAdvanced : (j : Int) < j + 1 := by omega
    refine ⟨⟨⟨hProgress', hNew, congrArg word hExtended, ?_, ?_⟩, hRemaining⟩, hAdvanced⟩
    · intro i hi
      have hSpace : 0 < r.1.capacity := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) r.1.fits.1
      have hShare : (w.forSlice r.1.fresh).own (r.1.id, r.1.offset + i) =
          w.ledger.capacity (r.1.id, r.1.offset + i) := Automation.ownerShare hNew hSpace
      rw [signed_word (by omega), Int.toNat_natCast, hShare]
      exact ⟨⟨by omega, hi, w.ledger.positive _⟩, by omega, by omega, access i (by omega)⟩
    · intro i hi
      by_cases hj : i = j
      · rw [hj, ← hSize, ← hFrame, signed_word (by omega), Int.toNat_natCast]
        rw [signed_word (n := j) (by omega), Int.toNat_natCast, ← hSize, ← hFrame] at hLast
        exact hLast
      · exact (hKeep i (by omega)).trans (hPrefix i (by omega))
  · intro hExit
    refine ⟨hLoan, Or.inl hRoom, ?_⟩
    intro r hLen _ _ _ hSafeEOF hLastText hSafe hKeep hPrivate hFrame _ _ _ _ _
    have hFinal : r.1.fresh = true ∨ r.1.capacity = 0 := hPrivate.resolve_left hPrivateInput
    have hReturned : r.2.1.size = args.1.size := by omega
    rw [hReturned] at hLen
    refine ⟨⟨⟨hLen, hSafeEOF hEOF, hLastText.resolve_left (fun h => h hEOF)⟩, ?_, ?_⟩, hFinal⟩
    · intro i hi
      exact ⟨(hSafe i (by omega)).1, (hAccess i (by omega)).2⟩
    · intro i hi
      exact (hKeep i (by omega)).trans (hPrefix i (by omega))
