open GV GV.Mem

namespace UUIDBuffer

abbrev Buf := Slice (BitVec 8)
def buf (w : World) : Buf := ⟨w.next,0,36,36,false,by decide⟩
def allocated (w : World) := w.alloc (zeros (BitVec 8) 0 w)

variable {w v : World} {s : Buf}

def Readable (w : World) (s : Buf) := ∀ i, i < s.size → 0 < w.own (s.at i)

theorem is16 (s : Buf) : (word s.size == BitVec.ofNat 64 16) = true ↔ s.size = 16 := by
  rw [beq_iff_eq]
  exact GV.Automation.wordInj (Nat.lt_of_le_of_lt s.fits.1 s.fits.2.1) (by decide : 16 < wordLimit)

theorem val36 : (BitVec.ofNat 64 36).toInt = 36 := rfl
theorem val0 : (BitVec.ofNat 64 0).toInt = 0 := rfl
theorem subOk (w : World) : safe (subslice (buf w) 0 36) := by
  rw [safe_subslice]
  exact ⟨by decide,by decide,Nat.le_refl 36⟩

theorem subEq (w : World) : eval (subslice (buf w) 0 36) = buf w := by rfl

theorem current (hw : w.valid) (hs : Readable w s) (size : s.size = 16) (i : Word) :
    Mem.read (allocated w) s i.toInt = Mem.read w s i.toInt := by
  have old := Slice.exists_of_share hw hs (by omega)
  have ne : s.id ≠ w.next := Nat.ne_of_lt old
  simp [Mem.read, allocated, ne]

theorem calleePre (hw : w.valid) (hs : Readable w s) (size : s.size = 16) :
    claim (helper0.pre (allocated w) (buf w,s,())) := by
  have old := Slice.exists_of_share hw hs (by omega)
  simp only [helper0, claim_both, claimBind, claimIndices, claimPure, eval, safe, lift2, element,
    val36, size, true_and, and_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, buf]
  refine ⟨⟨by decide, by decide⟩, fun i hi j hj => ?_⟩
  change i < 36 at hi
  change j < 16 at hj
  rw [signed_word (by omega),signed_word (by omega)]
  refine ⟨by omega, fun e => ?_⟩
  have eq : w.next = s.id := congrArg Prod.fst e
  omega

structure Filled (w : World) (s : Buf) (v : World) : Prop where
  valid : v.valid
  frame : Frame (fun _ => False) w v
  owned : (buf w).owned w v
  bytes : safe (byteString v (buf w))
  post : claim (helper0.post (allocated w) (buf w,s,()) () v)

theorem fill {o : Calls} (hw : w.valid) (hs : Readable w s) (size : s.size = 16)
    (calls : Meets o 0 helper0) :
    ∃ v, o (Buf × Buf × Unit) Unit 0 (allocated w) (buf w,s,()) = some ((),v) ∧ Filled w s v := by
  have av : (allocated w).valid := valid_alloc _ hw
  have fresh : ∀ l, Slice.region (buf w) 0 (buf w).size l → (allocated w).full l := by
    intro l hl
    exact World.alloc_new_full hl.2.1
  have loan : helper0.borrow (allocated w) (buf w,s,()) := by
    constructor
    · rintro l (h|h|h)
      · exact (fresh l h).1
      · obtain ⟨i,rfl,_,hi⟩ := Slice.region_elim h
        exact World.alloc_keeps_own hw (hs i (by simpa using hi))
      contradiction
    · rintro l (h|h)
      · exact fresh l h
      contradiction
  obtain ⟨⟨⟩,v,run,post,hf,hv⟩ := calls _ _ av loan (calleePre hw hs size)
  have allFull : ∀ i, i < 36 → v.full ((buf w).at i) :=
    fun i hi => hf.keeps_full av (fresh _ (Slice.region_at.mpr hi))
  refine ⟨v,run,hv,?_,Or.inr ⟨Nat.le_refl _,allFull⟩,?_,post⟩
  · have step : Frame (InRegion (fun _ => False) w) w (allocated w) :=
      frame_alloc _ (Frame.refl _ _)
    apply Frame.ofRegion
    apply step.trans
    apply hf.mono
    rintro l (h|h)
    · exact Or.inr (Nat.le_of_eq h.2.1.symm)
    contradiction
  · simp only [byteString,safe]
    exact fun i hi => (allFull i hi).1
