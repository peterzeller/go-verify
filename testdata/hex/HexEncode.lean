import Proof.HexLemmas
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
  simp only [encodeSpec, contract, test_claim] at post

  rw [post.1]
  simp [program, claim, both, safe, eval, a, word, BitVec.ofNat_mul]
