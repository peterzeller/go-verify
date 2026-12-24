import Proof.HexContract
import Generated.Decode
namespace HexProof
open GV GV.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def decode := strengthened program decodeSpec pack

theorem badDigit (x : Byte) :
    decide (Int.ofNat x.toNat > Int.ofNat (BitVec.ofNat 8 15).toNat) =
    decide (x.toNat > 15) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem castByte (x : Byte) : BitVec.ofInt 8 (Int.ofNat x.toNat) = x := by
  simp

theorem oddSize (n : Nat) :
    (word (n % 2) == BitVec.ofNat 64 1) = decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide

theorem complete {w : World} {a : Args} {i : Nat} {u : World} {err : Option Error}
    (prev : Output w a (decAt w a) i u) (bound : 2*i ≤ a.src.size)
    (done : err = none → i = a.src.size/2)
    (stop : Ordered a decLen → Stop w a.src i err) :
    claim (decode.spec.post w a (pack (i,err)) u) := by
  refine (test_claim _).mpr ⟨(i,err), rfl, ?_⟩
  refine (test_claim _).mpr ⟨prev, by omega, done, fun order => ⟨stop order, fun valid => ?_⟩⟩
  obtain ⟨count, ok⟩ := success valid (stop order)
  exact Prod.ext count ok

theorem decode_run (w : World) (a : Args) (o : Calls)
    (valid : w.valid) (loan : decodeSpec.borrow w a) (space : a.src.size/2 ≤ a.dst.size)
    (post : GoResult → World → Prop)
    (close : ∀ x v, claim (decode.spec.post w a x v) →
      Frame (region a.dst (decLen a.src.size)) w v → v.valid → post x v) :
    Finishes o w (program.body w a.inputs) (.halt post) := by
  have fits := sizeFits a.src
  simp only [decodeSpec] at loan
  refine Finishes.bind trivial ?_
  refine Finishes.bind trivial ?_
  refine Finishes.bind trivial ?_
  refine Finishes.bind trivial ?_
  refine Finishes.bind (by simp [lift2, safe]) ?_
  refine loop (q := fun x v => claim (decode.spec.post w a x v))
    (region := region a.dst (decLen a.src.size)) (a.src.size/2)
    (fun i => (a.dst, word i, word (2*i+1), ())) (fun i u => Output w a (decAt w a) i u)
    valid empty close ?_
  intro i u le frame _ prev
  have bound : 2*i ≤ a.src.size := by omega
  have ac := access valid loan space frame prev
  have wi := signed_word (n := i) (by omega)
  have wj := signed_word (n := 2*i+1) (by omega)
  have wp := signed_word (n := 2*i) (by omega)
  have pred : word (2*i+1) - BitVec.ofNat 64 1 = word (2*i) := by
    change word (2*i+1) - word 1 = _
    rw [← Automation.wordSub (show 1 ≤ 2*i+1 by omega)]
    simp
  refine ⟨by simp [safe], ?_, ?_⟩
  · intro step
    simp only [eval, wj, size_signed, decide_eq_true_eq] at step
    have lt : 2*i+1 < a.src.size := by omega
    obtain ⟨pOK, pEq⟩ := readAt ac (i := 2*i) (by omega)
    obtain ⟨qOK, qEq⟩ := readAt ac lt
    let p := get u a.src (2*i)
    let q := get u a.src (2*i+1)
    have oldP := (ac.src (2*i) (by omega)).2 (by unfold decLen; omega)
    have oldQ := (ac.src (2*i+1) lt).2 (by unfold decLen; omega)
    obtain ⟨hiOK, hiEq⟩ := reverse_lookup p
    obtain ⟨loOK, loEq⟩ := reverse_lookup q
    simp only [vc, lift1, lift2, safe, eval, true_and, pred, wp, wi, wj, addWord, pEq, qEq, badDigit, castByte]
    refine ⟨pOK, qOK, hiOK, loOK, ?_, ?_⟩
    · intro invalid
      have h : (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_true invalid
      have badP : digit p ≥ 16 := by omega
      refine complete prev bound (err := some (.invalid p)) (by simp) ?_
      intro order
      unfold Stop
      rw [← oldP order]
      exact ⟨bound, by rw [if_neg (show 2*i ≠ a.src.size by omega), if_pos badP]⟩
    · intro good
      have hi : (eval (lookup reverseTable p)).toNat < 16 := by
        have h : ¬ (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_false good
        omega
      have okP : ¬ digit p ≥ 16 := by omega
      refine ⟨?_, ?_⟩
      · intro invalid
        have h : (eval (lookup reverseTable q)).toNat > 15 := of_decide_eq_true invalid
        refine complete prev bound (err := some (.invalid q)) (by simp) ?_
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
        refine ⟨loc, ⟨⟨by decide, trivial⟩, trivial⟩, full, reg, ?_, by omega, extend prev ok⟩
        rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
  · intro exit
    simp only [eval, wj, size_signed, decide_eq_false_iff_not] at exit
    have ge : ¬ 2*i+1 < a.src.size := by omega
    simp only [vc, lift2, safe, eval, true_and, pred, wp, remWord, oddSize, badDigit, castByte]
    refine ⟨⟨by decide, trivial⟩, ?_, ?_⟩
    · intro odd
      have parity : a.src.size % 2 = 1 := of_decide_eq_true odd
      have last : 2*i+1 = a.src.size := by omega
      obtain ⟨pOK, pEq⟩ := readAt ac (i := 2*i) (by omega)
      let p := get u a.src (2*i)
      obtain ⟨hiOK, hiEq⟩ := reverse_lookup p
      have oldP := (ac.src (2*i) (by omega)).2 (by unfold decLen; omega)
      rw [pEq]
      refine ⟨⟨⟨pOK, hiOK⟩, trivial⟩, ?_, ?_⟩
      · intro invalid
        have h : (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_true invalid
        refine ⟨⟨pOK, trivial⟩, complete prev bound (err := some (.invalid p)) (by simp) ?_⟩
        intro order
        unfold Stop
        rw [← oldP order]
        refine ⟨bound, ?_⟩
        rw [if_neg (show 2*i ≠ a.src.size by omega), if_pos (show digit p ≥ 16 by omega)]
      · intro good
        have h : ¬ (eval (lookup reverseTable p)).toNat > 15 := of_decide_eq_false good
        refine complete prev bound (err := some .length) (by simp) ?_
        intro order
        unfold Stop
        rw [← oldP order]
        refine ⟨bound, ?_⟩
        rw [if_neg (show 2*i ≠ a.src.size by omega), if_neg (show ¬ digit p ≥ 16 by omega), if_pos last]
    · intro even
      have parity : ¬ a.src.size % 2 = 1 := of_decide_eq_false even
      refine complete prev bound (err := none) (by intro; omega) (fun _ => ⟨bound, ?_⟩)
      rw [if_pos (show 2*i = a.src.size by omega)]


theorem decode_correct : TotalCorrect decode := by
  intro w a o valid loan _
  refine ⟨trivial, fun pre => ?_⟩
  exact decode_run w a o valid loan ((test_eval _).mp pre) _ (fun _ _ hp hf hv => ⟨hp,hf,hv⟩)

end HexProof

open HexProof GV GV.Mem

theorem digit_ok (x : Byte) :
    (eval («def.digit» x)).toNat = digit x := by
  have t : ∀ i : Fin 256,
      (eval («def.digit» (BitVec.ofNat 8 i.val))).toNat = digit (BitVec.ofNat 8 i.val) := by
    decide +kernel
  simpa using t x.toFin

theorem digit_safe (x : Byte) : safe («def.digit» x) := by
  simp [«def.digit», safe, safe_both]

theorem verified : TotalCorrect program := by
  rintro w ⟨dst,src,⟨⟩⟩ o valid loan _
  refine ⟨by rw [program]; simp [safe, eval], fun pre => ?_⟩
  let a : Args := ⟨dst,src⟩
  have space : a.src.size/2 ≤ a.dst.size := by
    rw [program] at pre
    simp only [eval, size_signed, decide_eq_true_eq, halfWord, signed_word (n := src.size/2) (by have := sizeFits src; omega)] at pre
    change src.size/2 ≤ dst.size
    omega
  refine decode_run w a o valid ?_ space _ ?_
  · constructor
    · exact fun _ h => loan.1 _ (Or.inr (Or.inl (within (Nat.le_refl _) h)))
    · exact fun _ h => loan.2 _ (Or.inl (within space h))
  rintro x v hp hf hv
  refine ⟨?_, hf.mono (fun _ h => Or.inl (within space h)), hv⟩
  obtain ⟨r,rfl,post⟩ := (test_claim _).mp hp
  have srcRead : Readable w src := Slice.reads_whole fun _ h => loan.1 _ (Or.inr (Or.inl h))
  obtain ⟨dw,dv⟩ := readableDst (dst := dst) valid hf (fun _ h => loan.2 _ (Or.inl h))
  simp only [decodeSpec, contract, test_claim, a] at post
  obtain ⟨n, err⟩ := r
  have success : err = none → n = src.size/2 := post.2.2.1
  have df := sizeFits dst
  have sf := sizeFits src
  simp only [a] at space
  rw [program]
  simp only [claim_both, claimImpl, claimBind, claimIndices, claimPure, safe, eval, true_and,
    Int.ofNat_eq_coe, Int.toNat_natCast, Int.natCast_nonneg, Nat.le_refl, decide_eq_true_eq,
    beq_iff_eq, test_claim, and_true, twiceWord, addWord, pack, halfWord, size_signed, digit_safe, digit_ok, lift2]
  have count : n ≤ src.size/2 := post.2.1
  have nw := signed_word (n := n) (by omega)
  have sw := signed_word (n := src.size/2) (by omega)
  have fits : n ≤ dst.size := by omega
  have prefix_ok (order : Ordered ⟨dst,src⟩ decLen) :
      claim («def.decodedPrefix» v dst (src.contents w) (word n)) := by
    simp only [«def.decodedPrefix», «def.decodedPair», claimBind, claimIndices, claimPure, claim_both,
      safe, eval, true_and, beq_iff_eq, decide_eq_true_eq, twiceWord, addWord, digit_safe, digit_ok,
      lift2, Int.ofNat_eq_coe]
    rw [nw, Int.toNat_natCast]
    intro i hi
    have p : 2*i < src.size := by omega
    have q : 2*i+1 < src.size := by omega
    obtain ⟨hp, hq, value⟩ : Decodes w src i (get v dst i) := post.1.1 i hi order
    simp only [signed_word (n := i) (by omega), signed_word (n := 2*i) (by omega),
      signed_word (n := 2*i+1) (by omega), evalGet, evalSeq p, evalSeq q]
    refine ⟨safeSeq p, safeSeq q, safeGet dv (by omega), ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast hp
    · exact_mod_cast hq
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, digit_ok, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
  have stopped_ok (stop : Stop w src n err) :
      claim («def.stopped» (src.contents w) (word (2*n)) (packError err)) := by
    obtain ⟨bound, stop⟩ := stop
    have idx := signed_word (n := 2*n) (by omega)
    simp only [«def.stopped», claimBind, claimImpl, claimPure, claim_both,
      safe, eval, true_and, and_true, beq_iff_eq, decide_eq_true_eq, addWord, digit_safe, digit_ok,
      lift2, Int.ofNat_eq_coe, Slice.length_contents, idx, show (16#8).toNat = 16 by rfl]
    constructor
    · intro same
      rw [if_pos (by omega)] at stop
      rw [stop]
      rfl
    intro lt
    have p : 2*n < src.size := by omega
    have next := signed_word (n := 2*n+1) (by omega)
    simp only [next, evalSeq p]
    rw [if_neg (Nat.ne_of_lt p)] at stop
    refine ⟨⟨safeSeq p, fun bad => ⟨safeSeq p, ?_⟩⟩, safeSeq p, fun good => ?_⟩
    · rw [if_pos (by omega)] at stop
      rw [stop]
      rfl
    rw [if_neg (by omega)] at stop
    constructor
    · intro last
      rw [if_pos (by omega)] at stop
      rw [stop]
      rfl
    intro more
    have q : 2*n+1 < src.size := by omega
    rw [if_neg (Nat.ne_of_lt q)] at stop
    simp only [evalSeq q]
    refine ⟨⟨safeSeq q, ?_⟩, safeSeq q, ?_⟩
    · exact_mod_cast stop.1
    · rw [stop.2]
      rfl
  have valid_safe : safe («def.validHex» (src.contents w)) := by
    simp only [«def.validHex», safe_both, safe, eval, items, digit_safe]
    exact ⟨by decide, fun _ => by simp⟩
  have valid_ok (ok : eval («def.validHex» (src.contents w)) = true) : ValidHex w src := by
    simp only [«def.validHex», items, eval_both, Bool.and_eq_true, eval, beq_iff_eq, Int.ofNat_eq_coe,
      Slice.length_contents, if_true, decide_eq_true_eq, digit_ok] at ok
    refine ⟨?_, fun i hi => ?_⟩
    · have h : Int.tmod ↑src.size 2 = 0 := ok.1
      rw [Int.tmod_eq_emod_of_nonneg (by omega)] at h
      omega
    · have h := ok.2 i hi
      have at_i : (src.contents w).getD i 0#8 = get w src i := by simp [HexProof.get, hi]
      rw [at_i] at h
      change (↑(digit (get w src i)) : Int) < 16 at h
      omega
  refine ⟨⟨⟨⟨?_, by decide, ?_⟩, ?_⟩, tailEq fits dw dv post.1.2⟩, ?_, fun order => ?_⟩
  · rw [nw]; change (0 : Int) ≤ ↑n; omega
  · rw [nw, sw]; omega
  · cases err with
    | none => exact fun _ => ⟨by decide, congrArg word (success rfl)⟩
    | some e => cases e <;> simp [packError]
  · simp only [«def.decodeOrder», indices, safe, eval, element, true_and, and_true, Int.toNat_natCast,
      size_signed, lift2]
    intro i hi
    have wi := signed_word (n := i) (by omega)
    rw [halfIndex (by omega), signed_word (by omega), Int.toNat_natCast]
    refine ⟨by decide, ?_⟩
    intro j hj
    rw [signed_word (by omega), wi, Int.toNat_natCast, Int.toNat_natCast]
    omega
  · have ordered : Ordered ⟨dst,src⟩ decLen := by
      simp only [«def.decodeOrder», indices, eval, element, Int.toNat_natCast, if_true, decide_eq_true_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne, size_signed, lift2] at order
      intro i hi j hj
      change i < src.size at hi
      change j < i/2 at hj
      specialize order i hi
      rw [halfIndex (by omega), signed_word (by omega), Int.toNat_natCast] at order
      specialize order j hj
      rw [signed_word (by omega), signed_word (by omega), Int.toNat_natCast, Int.toNat_natCast] at order
      exact order
    obtain ⟨stop, validInput⟩ := post.2.2.2 ordered
    refine ⟨⟨⟨srcRead, prefix_ok ordered⟩, srcRead, stopped_ok stop⟩, ⟨srcRead, valid_safe⟩, fun ok => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (validInput (valid_ok ok))
    exact ⟨⟨by decide, rfl⟩, rfl⟩
