import Proof.HexLemmas
namespace HexProof
open GV GV.Mem

theorem digit_lower {n : Nat} (h : n < 16) : digit (lower n) = n := by
  have inv : ∀ i : Fin 16, digit (lower i.val) = i.val := by decide +kernel
  exact inv ⟨_, h⟩

-- Encoding's output is valid input to Decode when passed at the returned
-- length. The two slices may have different capacities.
theorem encoded_digit {w : World} {s : Buffer} {i : Nat} {b : Byte}
    (h : Encodes w s i b) :
    digit b = (if i % 2 = 0 then (get w s (i/2)).toNat / 16
              else (get w s (i/2)).toNat % 16) ∧ digit b < 16 := by
  have bound : (get w s (i/2)).toNat < 256 := (get w s (i/2)).isLt
  unfold Encodes at h
  subst b
  rw [digit_lower (by split <;> omega)]
  exact ⟨rfl, by split <;> omega⟩

theorem roundTrip {a d : Args} {w u v : World} {n : Nat} {r : Result}
    (encOrder : Ordered a encLen) (decOrder : Ordered d decLen)
    (enc : claim (encodeSpec.post w a n u))
    (length : d.src.size = n)
    (bytes : ∀ k, k < n → get u d.src k = get u a.dst k)
    (dec : claim (decodeSpec.post u d r v)) :
    ValidHex u d.src ∧ r = (a.src.size, none) ∧
      ∀ k, k < a.src.size → get v d.dst k = get w a.src k := by
  simp only [encodeSpec, decodeSpec, contract, test_claim] at enc dec
  obtain ⟨rfl, out⟩ := enc
  have digits := fun k hk => encoded_digit (out.1 k hk encOrder)
  have valid : ValidHex u d.src := by
    refine ⟨by omega, fun k hk => ?_⟩
    rw [bytes k (by omega)]
    exact (digits k (by omega)).2
  have result : r = (a.src.size, none) := by
    rw [(dec.2.2.2 decOrder).2 valid, show d.src.size / 2 = a.src.size by omega]
  refine ⟨valid, result, fun k hk => ?_⟩
  subst r
  have eq := (dec.1.1 k hk decOrder).2.2
  have hi : 2*k < a.src.size*2 := by omega
  have lo : 2*k+1 < a.src.size*2 := by omega
  rw [bytes _ hi, bytes _ lo, (digits _ hi).1, (digits _ lo).1,
      if_pos (show 2*k % 2 = 0 by omega), if_neg (show (2*k+1) % 2 ≠ 0 by omega),
      show 2*k / 2 = k by omega, show (2*k+1) / 2 = k by omega] at eq
  apply BitVec.eq_of_toNat_eq
  omega

end HexProof
