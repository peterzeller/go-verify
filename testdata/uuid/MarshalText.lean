theorem marshalPost (hw : w.valid) (hs : Readable w s) (size : s.size = 16) (out : Filled w s v) :
    claim (program.spec.post w (s,()) (buf w,none,()) v) := by
  have hp := out.post
  simp only [helper0, claim_both] at hp
  have ok := (is16 s).mpr size
  simp only [program, claim_both, claimImpl, claimBind, claimIndices, claimPure, eval, safe,
    true_and, and_true, ok, Bool.not_true, Bool.false_eq_true, false_implies, val36, val0,
    subOk, subEq, out.bytes, current hw hs size] at hp ⊢
  exact ⟨rfl,fun _ => ⟨rfl,hp.1.1⟩⟩

end UUIDBuffer
open UUIDBuffer

set_option maxHeartbeats 1500000 in
theorem verified : TotalCorrect program := by
  rintro w ⟨s,⟨⟩⟩ o hw loan ⟨calls,_⟩
  refine ⟨trivial, fun _ => ?_⟩
  have hs : Readable w s := Slice.reads_whole fun _ h => loan.1 _ (.inl h)
  by_cases size : s.size = 16
  · have ok := (is16 s).mpr size
    obtain ⟨v,run,out⟩ := fill hw hs size calls
    refine Finishes.no (by simp [safe]) (by simp [eval,ok]) ?_
    refine Finishes.alloc (Finishes.bind ?_ ?_)
    · simp [safe, eval]
    refine Finishes.call ?_ run ?_
    · simp [lift2, safe, eval, freshSlice]
    refine Finishes.bind ?_ (Finishes.bind trivial ?_)
    · exact ⟨trivial,trivial,subOk w⟩
    refine Finishes.done ?_ ⟨marshalPost hw hs size out,out.frame,out.valid⟩
    simp [lift2,safe]
  · have bad : (word s.size == BitVec.ofNat 64 16) = false :=
      Bool.eq_false_iff.mpr (mt (is16 s).mp size)
    refine Finishes.yes (by simp [claim,safe,eval,bad]) ?_
    refine Finishes.bind trivial (Finishes.bind trivial (Finishes.done ?_ ⟨?_, Frame.refl _ _, hw⟩))
    · simp [lift2,safe]
    simp only [program, claim_both, claimImpl, claimBind, claimPure, eval, safe,
      true_and, bad, Bool.false_eq_true, false_implies, and_true]
    exact ⟨rfl,fun _ => rfl⟩
