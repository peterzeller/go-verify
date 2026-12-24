import Proof.HexContract
import Generated.Encode
namespace HexProof
open GV GV.Mem

def encode := strengthened program encodeSpec word

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem encode_run (w : World) (a : Args) (o : Calls)
    (valid : w.valid) (loan : encodeSpec.borrow w a) (space : a.src.size*2 ≤ a.dst.size)
    (post : Word → World → Prop)
    (close : ∀ x v, claim (encode.spec.post w a x v) →
      Frame (region a.dst (encLen a.src.size)) w v → v.valid → post x v) :
    Finishes o w (program.body w a.inputs) (.halt post) := by
  have fits := sizeFits a.dst
  simp only [encodeSpec] at loan
  refine Finishes.bind trivial ?_
  refine Finishes.bind (by simp [lift2, safe]) ?_
  refine Finishes.bind trivial ?_
  refine loop (q := fun x v => claim (encode.spec.post w a x v))
    (region := region a.dst (encLen a.src.size)) a.src.size
    (fun n => (a.dst, word (2*n), ())) (fun n u => Output w a (encAt w a) (2*n) u)
    valid empty close ?_
  intro n u le frame _ prev
  have ac := access valid loan space frame prev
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
    have nfits := sizeFits a.src
    have wn := signed_word (n := n) (by omega)
    have wj := signed_word (n := 2*n) (by omega)
    have wk := signed_word (n := 2*n+1) (by omega)
    simp only [vc, lift1, lift2, safe, eval, true_and, wn, addWord, wj, wk, same]
    obtain ⟨s1, f1, r1⟩ := location ac (i := 2*n) (by unfold encLen; omega)
    obtain ⟨s2, f2, r2⟩ := location ac (i := 2*n+1) (by unfold encLen; omega)
    refine ⟨readOK, s1, ⟨⟨by decide, safeHi⟩, trivial⟩, f1, r1, s2, ⟨safeLo, trivial⟩, f2, r2, ?_, lt, ?_⟩
    · rw [show 2*(n+1) = 2*n+2 by omega]
    · rw [show 2*(n+1) = 2*n+2 by omega]
      rw [← valHi, ← valLo] at updated
      exact updated
  · intro exit
    have eq : n = a.src.size := by
      have h : ¬n < a.src.size := of_decide_eq_false exit
      omega
    subst n
    rw [Nat.mul_comm] at prev
    simp only [vc, safe, eval, true_and]
    refine (test_claim _).mpr ⟨a.src.size*2, ?_, (test_claim _).mpr ⟨rfl, prev⟩⟩
    simp [word, BitVec.ofNat_mul]

theorem encode_correct : TotalCorrect encode := by
  intro w a o valid loan _
  refine ⟨trivial, fun pre => ?_⟩
  exact encode_run w a o valid loan ((test_eval _).mp pre) _ (fun _ _ hp hf hv => ⟨hp,hf,hv⟩)

end HexProof

open HexProof GV GV.Mem

theorem lower_ok (x : Byte) :
    eval («def.lower» x) = lower x.toNat := by
  have t : ∀ i : Fin 256, eval («def.lower» (BitVec.ofNat 8 i.val)) = lower i.val := by
    decide +kernel
  simpa using t x.toFin

theorem lower_safe (x : Byte) : safe («def.lower» x) := by
  simp [«def.lower», safe]

theorem verified : TotalCorrect program := by
  rintro w ⟨dst,src,⟨⟩⟩ o valid loan _
  refine ⟨by simp [program, safe], fun pre => ?_⟩
  let a : Args := ⟨dst,src⟩
  have space : a.src.size*2 ≤ a.dst.size := by
    simp only [program, eval, size_signed, decide_eq_true_eq] at pre
    change (src.size : Int) * 2 ≤ dst.size at pre
    change src.size*2 ≤ dst.size
    omega
  refine encode_run w a o valid ?_ space _ ?_
  · constructor
    · exact fun _ h => loan.1 _ (Or.inr (Or.inl (within (Nat.le_refl _) h)))
    · exact fun _ h => loan.2 _ (Or.inl (within space h))
  rintro x v hp hf hv
  refine ⟨?_, hf.mono (fun _ h => Or.inl (within space h)), hv⟩
  obtain ⟨r,rfl,post⟩ := (test_claim _).mp hp
  have srcRead : Readable w src := Slice.reads_whole fun _ h => loan.1 _ (Or.inr (Or.inl h))
  obtain ⟨dw,dv⟩ := readableDst (dst := dst) valid hf (fun _ h => loan.2 _ (Or.inl h))
  simp only [encodeSpec, contract, test_claim, a] at post
  obtain ⟨rfl, out⟩ := post
  have df := sizeFits dst
  have sf := sizeFits src
  simp only [a] at space
  rw [program]
  simp only [claim_both, claimImpl, claimBind, claimIndices, claimPure, safe, eval, true_and,
    Int.ofNat_eq_coe, Int.toNat_natCast, Int.natCast_nonneg, Nat.le_refl, decide_eq_true_eq,
    beq_iff_eq, test_claim, and_true, twiceWord, addWord]
  have encoded_ok (order : Ordered ⟨dst,src⟩ encLen) : claim («def.encoded» v dst (src.contents w)) := by
    simp only [«def.encoded», claimBind, claimNaturals, claim_both, claimPure, safe, eval, true_and,
      Int.ofNat_eq_coe, Int.toNat_natCast,
      Slice.length_contents, beq_iff_eq]
    intro i hi
    have h₀ : 2*i < dst.size := by omega
    have h₁ : 2*i+1 < dst.size := by omega
    have first := out.1 (2*i) (by omega) order
    have second := out.1 (2*i+1) (by omega) order
    simp only [Encodes, show 2*i/2 = i by omega, show 2*i%2 = 0 by omega, if_true] at first
    simp only [Encodes, show (2*i+1)/2 = i by omega, if_neg (show (2*i+1)%2 ≠ 0 by omega)] at second
    have pos₀ : ((2 : Nat) : Int) * ↑i = ↑(2*i) := by omega
    have pos₁ : (↑(2*i) : Int) + ((1 : Nat) : Int) = ↑(2*i+1) := by omega
    simp only [pos₀, pos₁, evalGet, evalSeq hi, lower_safe, lower_ok,
      BitVec.toNat_udiv, BitVec.toNat_umod]
    exact ⟨⟨safeGet dv h₀, ⟨⟨safeSeq hi, by decide⟩, trivial⟩, first⟩,
      safeGet dv h₁, ⟨⟨safeSeq hi, by decide⟩, trivial⟩, second⟩
  refine ⟨⟨by simp [word, BitVec.ofNat_mul], ?_⟩, ?_, fun order => ⟨?_, encoded_ok ?_⟩⟩
  · rw [size_signed, Int.toNat_natCast]
    exact tailEq space dw dv out.2
  · simp only [«def.encodeOrder», indices, safe, eval, lift2, element, true_and, and_true,
      Int.toNat_natCast, twiceWord, size_signed]
    intro i hi
    have wi := signed_word (n := i) (by omega)
    have wi2 := signed_word (n := 2*i) (by omega)
    rw [wi2, Int.toNat_natCast]
    intro j hj
    rw [signed_word (by omega), wi, Int.toNat_natCast, Int.toNat_natCast]
    omega
  · exact fun i h => srcRead i h
  · simp only [«def.encodeOrder», indices, eval, lift2, element, Int.toNat_natCast, if_true,
      decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, twiceWord, size_signed] at order
    intro i hi j hj
    change i < src.size at hi
    change j < i*2 at hj
    rw [Nat.mul_comm] at hj
    specialize order i hi
    rw [signed_word (by omega), Int.toNat_natCast] at order
    specialize order j hj
    rw [signed_word (by omega), signed_word (by omega), Int.toNat_natCast, Int.toNat_natCast] at order
    exact order
