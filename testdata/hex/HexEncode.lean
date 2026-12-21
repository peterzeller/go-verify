import Proof.HexLemmas
namespace HexProof
open GV GV.Mem

theorem encode_correct : TotalCorrect encode := by
  apply total
  intro w a o valid loan _
  refine ⟨trivial, ?_⟩
  intro pre
  have space : a.src.size*2 ≤ a.dst.size := (test_eval _).mp pre
  have fits := sizeFits a.dst
  simp only [encode, encodeSpec] at loan
  unfold encode
  simp only [rangeLoop, vc, Mem.Inv, claim_both, test_claim]
  constructor
  · exact ⟨⟨⟨trivial, decide_eq_true (Nat.zero_le _)⟩, trivial, empty⟩, trivial, by
      simp only [eval]; omega⟩
  rintro n j u frame _ ⟨⟨hn, rfl, prev⟩, _⟩
  have ac := access valid loan space frame prev
  have le : n ≤ a.src.size := of_decide_eq_true hn.2
  refine ⟨trivial, ?_, ?_⟩
  · intro step
    have lt : n < a.src.size := of_decide_eq_true step
    obtain ⟨readOK, same⟩ := readAt ac lt
    let x := get u a.src n
    have old := (ac.src n lt).2 (by unfold encLen; omega)
    obtain ⟨hi, lo⟩ := splitByte x
    have byte : x.toNat < 256 := x.isLt
    obtain ⟨safeHi, valHi⟩ := lookup_ok (x := x >>> 4) (by omega)
    obtain ⟨safeLo, valLo⟩ := lookup_ok (x := x &&& 15) (by omega)
    rw [hi] at valHi
    rw [lo] at valLo
    have first : encAt w a (2*n) (lower (x.toNat / 16)) := by
      intro order
      simp only [Encodes, x, old order, show 2*n / 2 = n by omega, show 2*n % 2 = 0 by omega, if_true]
    have second : encAt w a (2*n+1) (lower (x.toNat % 16)) := by
      intro order
      simp only [Encodes, x, old order, show (2*n+1) / 2 = n by omega, if_neg (show (2*n+1) % 2 ≠ 0 by omega)]
    have updated := extend (extend prev first) second
    obtain ⟨s1, f1, r1⟩ := location ac (i := 2*n) (by unfold encLen; omega)
    obtain ⟨s2, f2, r2⟩ := location ac (i := 2*n+1) (by unfold encLen; omega)
    rw [same]
    simp only [put, vc]
    refine ⟨readOK, s1, ⟨safeHi, trivial⟩, f1, r1, s2, ⟨safeLo, trivial⟩, f2, r2, ?_, ?_⟩
    · change 2*n+2 < wordLimit
      omega
    · unfold x at valHi valLo
      simp only [eval, valHi, valLo]
      exact ⟨⟨⟨⟨trivial, decide_eq_true lt⟩, by omega, updated⟩, trivial, by omega⟩, by omega⟩
  · intro exit
    have eq : n = a.src.size := by
      have h : ¬n < a.src.size := of_decide_eq_false exit
      omega
    subst n
    rw [Nat.mul_comm] at prev
    exact ⟨show a.src.size*2 < wordLimit by omega, (test_claim _).mpr ⟨rfl, prev⟩⟩
end HexProof
