import Generated.scanTokens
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
  constructor
  · grind
  intro hInit hReady hCount hFile hLimit
  refine ⟨by grind, ?_⟩
  -- The loop carries the scanner followed by the local parser.
  intro state hId hNil hOwned hLive hRead hValid _ _ hRemaining hStart _ _ hBudget _ _ _
  have hReadState : state.1.nil = false ∧ 0 < w.own (state.1.id, 0) := ⟨hLive, hRead⟩
  refine ⟨by rw [hId, hNil]; exact access.2,
    ⟨⟨hLive, hReadState, hValid⟩, hReadState, hRemaining⟩, ?_⟩
  intro scanned hOpen hPermission hNextReady _ _ hNonneg _ hProgress hEOF hBacking hView
  have hNewId : scanned.2.1.id = args.1.id := hBacking.trans hId
  have hNewNil : scanned.2.1.nil = args.1.nil := hView.trans hNil
  have hViewPreserved : scanned.2.1.id = args.1.id ∧ scanned.2.1.nil = args.1.nil :=
    ⟨hNewId, hNewNil⟩
  have hReadable : scanned.2.1.nil = false ∧ 0 < w.own (scanned.2.1.id, 0) :=
    ⟨hOpen, hPermission⟩
  have hScanner : (scanned.2.1.nil = false ∧
      (scanned.2.1.nil = false ∧ 0 < w.own (scanned.2.1.id, 0)) ∧ scanned.2.1.contents.1 = true) ∧
      (scanned.2.1.nil = false ∧ 0 < w.own (scanned.2.1.id, 0)) ∧ 0 ≤ scanned.2.1.contents.2.1.toInt :=
    ⟨⟨hOpen, hReadable, hNextReady⟩, hReadable, hNonneg⟩
  have hRoom : (state.2.1.1.size : Int) < 16777216 := by omega
  have hLoan : ∀ i, i < state.2.1.1.capacity →
      0 < (w.forSlice state.2.1.1.fresh).own (state.2.1.1.id, state.2.1.1.offset + i) ∧
      (w.forSlice state.2.1.1.fresh).own (state.2.1.1.id, state.2.1.1.offset + i) =
        w.ledger.capacity (state.2.1.1.id, state.2.1.1.offset + i) := by
    intro i hi
    rw [Automation.ownerShare hOwned (by omega)]
    exact ⟨w.ledger.positive _, rfl⟩
  constructor
  · intro hSemi _
    have hLess : scanned.2.1.contents.2.1.toInt < state.1.contents.2.1.toInt :=
      hProgress.resolve_left (by simp [hSemi])
    have hSmaller : (state.2.1.1.size : Int) + scanned.2.1.contents.2.1.toInt < 16777216 := by omega
    exact ⟨⟨⟨hViewPreserved, hOwned, ⟨hScanner, hStart⟩, hReadable, hSmaller⟩, hReadable, hNonneg⟩, hLess⟩
  intro hKept
  -- Both branches append. Only the branch retaining the literal can reach EOF.
  constructor
  case' left => intro hReal _ rendered
  case' right => intro hHasText
  all_goals
    refine ⟨access.1, hFile, ?_⟩
    intro pos
    refine ⟨hLoan, Or.inl hRoom, ?_⟩
    intro r hLen hLastBound hLastShare hLast hSafeEOF hText _ _ hPrivate hFrame _ _ _ _ _
    have hSize : r.1.size = r.2.1.size + 1 := by
      have hFits : r.1.size < wordLimit := Nat.lt_of_le_of_lt r.1.fits.1 r.1.fits.2.2.1
      rw [← Automation.wordSucc] at hLen
      exact (Automation.wordInj hFits (by omega)).mp hLen
    constructor
    · intro hEnd
      first
      | exact False.elim (hReal hEnd)
      | have hEmpty : scanned.1.2.2.1 = [] := hEOF.resolve_left (fun h => h hEnd)
        have hIndex : ((↑r.1.size - 1 : Int).bmod (2 ^ 64)).toNat = r.2.1.size := by
          rw [Int.bmod_eq_self_of_le (by omega) (by omega)]
          omega
        refine ⟨⟨⟨⟨hStart, by omega⟩, hSafeEOF hEmpty, hText.resolve_left (fun h => h hEmpty)⟩,
          hSafeEOF hEmpty, ?_⟩, hNewId, hNewNil⟩
        rw [hIndex, hLast]
        exact hEnd
    · intro hMore
      have hLess : scanned.2.1.contents.2.1.toInt < state.1.contents.2.1.toInt :=
        hProgress.resolve_left hMore
      have hNew : r.1.fresh = true ∨ r.1.capacity = 0 := by
        exact hPrivate.resolve_left (fun h => hOwned.elim (fun hT => by simp [hT] at h) h.2)
      have hSmaller : (r.1.size : Int) + scanned.2.1.contents.2.1.toInt < 16777216 := by omega
      exact ⟨⟨⟨hViewPreserved, hNew, ⟨hScanner, hStart⟩, hReadable, hSmaller⟩, hReadable, hNonneg⟩, hLess⟩
