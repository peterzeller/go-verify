import Proof.HexLemmas
namespace HexProof
open GV GV.Mem

theorem complete {w : World} {a : Args} {i : Nat} {u : World} {err : Option Error}
    (prev : Output w a (decAt w a) i u) (bound : 2*i ≤ a.src.size)
    (stop : Ordered a decLen → Stop w a.src i err) :
    claim (decodeSpec.post w a (i, err) u) := by
  refine (test_claim _).mpr ⟨prev, by omega, fun order => ⟨stop order, fun valid => ?_⟩⟩
  obtain ⟨count, ok⟩ := success valid (stop order)
  exact Prod.ext count ok

theorem decode_correct : TotalCorrect decode := by
  apply total
  intro w a o valid loan _
  refine ⟨trivial, ?_⟩
  intro pre
  have space : a.src.size/2 ≤ a.dst.size := (test_eval _).mp pre
  have fits := sizeFits a.src
  unfold decode
  simp only [vc, Mem.Inv, test_claim]
  constructor
  · exact ⟨⟨trivial, Nat.zero_le _, empty⟩, trivial, by simp only [eval]; omega⟩
  rintro _ ⟨i,j⟩ u frame _ ⟨⟨eq, bound, prev⟩, _⟩
  change j = 2*i+1 at eq
  subst j
  change 2*i ≤ a.src.size at bound
  change Output w a (decAt w a) i u at prev
  simp only [decode, decodeSpec] at loan
  have ac := access valid loan space frame prev
  have pred : (↑(2*i+1) : Int) - 1 = ↑(2*i) := by omega
  refine ⟨trivial, ?_, ?_⟩
  · intro step
    have lt : 2*i+1 < a.src.size := of_decide_eq_true step
    obtain ⟨pOK, pEq⟩ := readAt ac (i := 2*i) (by omega)
    obtain ⟨qOK, qEq⟩ := readAt ac lt
    let p := get u a.src (2*i)
    let q := get u a.src (2*i+1)
    have oldP := (ac.src (2*i) (by omega)).2 (by unfold decLen; omega)
    have oldQ := (ac.src (2*i+1) lt).2 (by unfold decLen; omega)
    obtain ⟨hiOK, hiEq⟩ := reverse_lookup p
    obtain ⟨loOK, loEq⟩ := reverse_lookup q
    simp only [pairStep, vc, pred, pEq, qEq]
    refine ⟨pOK, qOK, hiOK, loOK, trivial, ?_, ?_⟩
    · intro invalid
      have h : (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_true invalid
      have badP : digit p ≥ 16 := by omega
      refine ⟨trivial, complete prev bound (err := some (.invalid p)) ?_⟩
      intro order
      unfold Stop
      rw [← oldP order]
      exact ⟨bound, by rw [if_neg (show 2*i ≠ a.src.size by omega), if_pos badP]⟩
    · intro good
      have hi : (eval (lookup reverseTable p)).toNat < 16 := by
        have h : ¬ (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_false good
        omega
      have okP : ¬ digit p ≥ 16 := by omega
      refine ⟨trivial, ?_, ?_⟩
      · intro invalid
        have h : (eval (lookup reverseTable q)).toNat > 15 := of_decide_eq_true invalid
        refine ⟨trivial, complete prev bound (err := some (.invalid q)) ?_⟩
        intro order
        unfold Stop
        rw [← oldP order, ← oldQ order]
        refine ⟨bound, ?_⟩
        rw [if_neg (show 2*i ≠ a.src.size by omega), if_neg okP, if_neg (Nat.ne_of_lt lt)]
        exact ⟨show digit q ≥ 16 by omega, rfl⟩
      · intro goodQ
        have lo : (eval (lookup reverseTable q)).toNat < 16 := by
          have h : ¬ (eval (lookup reverseTable q)).toNat > 15 := of_decide_eq_false goodQ
          omega
        have stored := joinByte _ _ hi lo
        rw [hiEq, loEq] at stored
        have ok : decAt w a i
            ((eval (lookup reverseTable p) <<< 4) ||| eval (lookup reverseTable q)) := by
          intro order
          unfold Decodes
          rw [← oldP order, ← oldQ order]
          exact ⟨show digit p < 16 by omega, show digit q < 16 by omega, stored⟩
        obtain ⟨loc, full, reg⟩ := location ac (i := i) (by unfold decLen; omega)
        simp only [put, vc]
        refine ⟨loc, ⟨trivial, trivial⟩, full, reg, ?_, ?_⟩
        · change i+1 < wordLimit ∧ 2*i+1+2 < wordLimit
          omega
        · simp only [eval]
          exact ⟨⟨⟨by omega, by omega, extend prev ok⟩, trivial, by omega⟩, by omega⟩
  · intro exit
    have ge : ¬ 2*i+1 < a.src.size := of_decide_eq_false exit
    simp only [finish, vc, pred]
    refine ⟨trivial, ?_, ?_⟩
    · intro odd
      have parity : a.src.size % 2 = 1 := of_decide_eq_true odd
      have last : 2*i+1 = a.src.size := by omega
      obtain ⟨pOK, pEq⟩ := readAt ac (i := 2*i) (by omega)
      let p := get u a.src (2*i)
      obtain ⟨hiOK, hiEq⟩ := reverse_lookup p
      have oldP := (ac.src (2*i) (by omega)).2 (by unfold decLen; omega)
      rw [pEq]
      refine ⟨pOK, hiOK, trivial, ?_, ?_⟩
      · intro invalid
        have h : (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_true invalid
        refine ⟨trivial, complete prev bound (err := some (.invalid p)) ?_⟩
        intro order
        unfold Stop
        rw [← oldP order]
        refine ⟨bound, ?_⟩
        rw [if_neg (show 2*i ≠ a.src.size by omega), if_pos (show digit p ≥ 16 by omega)]
      · intro good
        have h : ¬ (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_false good
        refine ⟨trivial, complete prev bound (err := some .length) ?_⟩
        intro order
        unfold Stop
        rw [← oldP order]
        refine ⟨bound, ?_⟩
        rw [if_neg (show 2*i ≠ a.src.size by omega), if_neg (show ¬ digit p ≥ 16 by omega), if_pos last]
    · intro even
      have parity : ¬ a.src.size % 2 = 1 := of_decide_eq_false even
      refine ⟨trivial, complete prev bound (err := none) (fun _ => ⟨bound, ?_⟩)⟩
      rw [if_pos (show 2*i = a.src.size by omega)]

end HexProof
