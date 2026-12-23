import Generated.encodeHex

open GV GV.Mem
namespace UUIDProof

abbrev Byte := BitVec 8
abbrev Buf := Slice Byte
def get (w : World) (s : Buf) (i : Nat) : Byte := Mem.dec (w.heap (s.at i))
def region (s : Buf) := Slice.region s 0 s.size
noncomputable def lower (x : Byte) := eval («def.lower» x)

theorem twice (i : Nat) : BitVec.ofNat 64 2 * word i = word (2*i) := by
  simp [word, BitVec.ofNat_mul]

theorem nextWord (i : Nat) : word i + BitVec.ofNat 64 1 = word (i+1) :=
  (word_succ _).symm

theorem lowerSame (x : Byte) : eval («helper0.def.lower» x) = lower x := by rfl

theorem readVal (w : World) (s : Buf) (i : Nat) :
    eval (read w s (↑i)) = get w s i := by simp [Mem.read, eval, get]

theorem seqVal {w : World} {s : Buf} {i : Nat} (h : i < s.size) :
    eval (seqAt (BitVec.ofNat 8 0) (s.contents w) (↑i : Int)) = get w s i := by
  simp [seqAt, eval, get, h]

theorem fits (s : Buf) : s.size < wordLimit := Nat.lt_of_le_of_lt s.fits.1 s.fits.2.1

theorem reg {s : Buf} {l : Loc} (h : region s l) :
    ∃ i, i < s.size ∧ s.at i = l := by
  obtain ⟨i, rfl, _, hi⟩ := Slice.region_elim h
  exact ⟨i, by simpa using hi, rfl⟩

-- Extract exactly the properties of the imported GoVerify contract used by
-- one call. This proof uses neither the lookup table nor the Encode loop.
structure Encoded (w v : World) (d s : Buf) : Prop where
  pairs : ∀ i, i < s.size →
    get v d (2*i) = lower (get w s i / 16) ∧
    get v d (2*i+1) = lower (get w s i % 16)
  tail : ∀ i, i < d.size → 2*s.size ≤ i → get v d i = get w d i

set_option maxHeartbeats 1500000 in
theorem encoded {w v : World} {d s : Buf} {r : Word}
    (space : 2*s.size ≤ d.size)
    (apart : ∀ i, i < 2*s.size → ∀ j, j < s.size → d.at i ≠ s.at j)
    (post : claim (helper0.post w (d,s,()) r v)) : Encoded w v d s := by
  have ds := fits d
  have ss := fits s
  have hp := post.2
  simp only [helper0, «helper0.def.encodeOrder», «helper0.def.encoded», naturals, GV.Mem.contents,
    eval_both, eval_either, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', eval, indices, Int.ofNat_eq_coe, Int.toNat_natCast, if_true,
    decide_eq_true_eq, beq_iff_eq, twice, lift2, element, size_signed, lowerSame] at hp
  obtain ⟨⟨rfl, tail⟩, pairs⟩ := hp
  constructor
  · rcases pairs with bad | pairs
    · exfalso
      apply of_decide_eq_false bad
      intro i hi
      rw [signed_word (by omega), Int.toNat_natCast]
      intro j hj
      rw [signed_word (by omega), signed_word (by omega), Int.toNat_natCast, Int.toNat_natCast]
      exact beq_eq_false_iff_ne.mpr (apart j (by omega) i hi)
    intro i hi
    specialize pairs i (by simpa using hi)
    have even : ((2 : Nat) : Int) * ↑i = ↑(2*i) := by omega
    have odd : (↑(2*i) : Int) + ((1 : Nat) : Int) = ↑(2*i+1) := by omega
    rw [even, odd, readVal, readVal, seqVal hi] at pairs
    exact pairs
  · intro i hi ge
    specialize tail i hi
    rw [decide_eq_false_iff_not, BitVec.mul_comm, twice, signed_word (by omega), signed_word (by omega),
      readVal, readVal] at tail
    exact tail.resolve_left (by omega)

-- The layout is a finite map from output positions to nibbles. Separators
-- have no source. Check each group against this map once, for all inputs.
def slot (k : Nat) : Option (Nat × Bool) :=
  if k = 8 ∨ k = 13 ∨ k = 18 ∨ k = 23 then none else
    let j := k - (if k < 8 then 0 else if k < 13 then 1 else if k < 18 then 2 else if k < 23 then 3 else 4)
    some (j / 2, decide (j % 2 = 0))

noncomputable def expected (w : World) (s : Buf) (k : Nat) : Byte :=
  match slot k with
  | none => 45
  | some (j, hi) => lower (if hi then get w s j / 16 else get w s j % 16)

def Group (k j n : Nat) : Prop :=
  ∀ i, i < n → slot (k + 2*i) = some (j+i,true) ∧ slot (k + (2*i+1)) = some (j+i,false)

instance (k j n : Nat) : Decidable (Group k j n) := by unfold Group; infer_instance

structure Input (w : World) (d s : Buf) : Prop where
  valid : w.valid
  space : 36 ≤ d.size
  size : s.size = 16
  full : ∀ i, i < d.size → w.full (d.at i)
  pos : ∀ i, i < s.size → 0 < w.own (s.at i)
  apart : ∀ i, i < 36 → ∀ j, j < s.size → d.at i ≠ s.at j

structure Done (w : World) (d s : Buf) (k : Nat) (u : World) : Prop where
  valid : u.valid
  frame : Frame (region d) w u
  written : ∀ i, i < k → get u d i = expected w s i
  tail : ∀ i, i < d.size → k ≤ i → get u d i = get w d i

variable {w u v : World} {d s : Buf} {k : Nat}

theorem sourceEq (a : Input w d s) (st : Done w d s k u) (hk : k ≤ 36)
    {i : Nat} (hi : i < s.size) : get u s i = get w s i := by
  by_cases h : region d (s.at i)
  · obtain ⟨j,hj,e⟩ := reg h
    have le : k ≤ j := by
      apply Nat.le_of_not_gt
      intro h
      exact a.apart j (by omega) i hi e
    simpa only [get, e] using st.tail j hj le
  unfold get
  rw [st.frame.heap_at (World.held a.valid (a.pos i hi)) h]

theorem dash (a : Input w d s) (st : Done w d s k u) (hk : k < 36) (sep : slot k = none) :
    Done w d s (k+1) (u.write (d.at k) (Mem.enc (45 : Byte))) := by
  have h : region d (d.at k) := Slice.region_at.mpr (Nat.lt_of_lt_of_le hk a.space)
  refine ⟨valid_write _ _ st.valid, (frame_write _ st.frame.toRegion (.inl h)).ofRegion, ?_, ?_⟩
  · intro i hi
    by_cases e : i = k
    · subst i
      simp [get, expected, sep, Mem.dec_enc]
    simpa [get, e] using st.written i (by omega)
  · intro i hi le
    have e : i ≠ k := by omega
    simpa [get, e] using st.tail i hi (by omega)

noncomputable def view (d : Buf) (lo hi : Nat) := eval (subslice d lo hi)
theorem viewAt {b : Buf} {lo hi : Nat} (le : lo ≤ hi) (fit : hi ≤ b.size) (i : Nat) :
    (view b lo hi).at i = b.at (lo+i) := by
  have := b.fits.1
  simpa only [Int.toNat_natCast] using
    subslice_at (s := b) (lo := ↑lo) (hi := ↑hi) (by omega) (by omega) (by omega) i

theorem viewSize {b : Buf} {lo hi : Nat} (le : lo ≤ hi) (fit : hi ≤ b.size) :
    (view b lo hi).size = hi-lo := by
  have := b.fits.1
  simpa only [Int.toNat_natCast] using
    subslice_size (s := b) (lo := ↑lo) (hi := ↑hi) (by omega) (by omega) (by omega)

-- Compose a call on an arbitrary subrange. The first and last calls lend
-- the entire remaining destination, so the callee's tail guarantee matters.
set_option maxHeartbeats 1500000 in
theorem block {o : Calls} (a : Input w d s) (calls : Meets o 0 helper0)
    (st : Done w d s k u) (j n finish : Nat) (layout : Group k j n)
    (src : j+n ≤ s.size) (space : k+2*n ≤ finish) (fit : finish ≤ d.size)
    (limit : k+2*n ≤ 36) :
    ∃ (r : Word) (v : World), o (Buf × Buf × Unit) Word 0 u (view d k finish, view s j (j+n), ()) = some (r,v) ∧
      Done w d s (k+2*n) v := by
  let dst := view d k finish
  let inp := view s j (j+n)
  have ds : dst.size = finish-k := viewSize (by omega) fit
  have ss : inp.size = n := by unfold inp; rw [viewSize (by omega) src]; omega
  have da : ∀ i, dst.at i = d.at (k+i) := viewAt (by omega) fit
  have sa : ∀ i, inp.at i = s.at (j+i) := viewAt (by omega) src
  have sub : ∀ l, region dst l → region d l := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := reg hl
    rw [da]
    exact Slice.region_at.mpr (by omega)
  have full : ∀ l, region dst l → u.full l := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := reg (sub l hl)
    exact st.frame.keeps_full a.valid (a.full i hi)
  have loan : helper0.borrow u (dst,inp,()) := by
    constructor
    · rintro l (h|h|h)
      · exact (full l h).1
      · obtain ⟨i,hi,rfl⟩ := reg (s := inp) h
        rw [sa]
        exact st.frame.keeps_own a.valid (a.pos _ (by omega))
      · contradiction
    · rintro l (h|h)
      · exact full l h
      · contradiction
  have pre : claim (helper0.pre u (dst,inp,())) := by
    simp only [helper0, claim, safe, eval, true_and, size_signed, decide_eq_true_eq]
    change (inp.size : Int) * 2 ≤ dst.size
    omega
  obtain ⟨r,v,run,post,hf,hv⟩ := calls u (dst,inp,()) st.valid loan pre
  have out := encoded (by omega) (fun i hi l hl => by
    rw [da, sa]; exact a.apart _ (by omega) _ (by omega)) post
  have keep : ∀ i, i < d.size → (i < k ∨ finish ≤ i) → get v d i = get u d i := by
    intro i hi outside
    have old := World.held st.valid (st.frame.keeps_own a.valid (a.full i hi).1)
    unfold get
    rw [hf.heap_at old]
    rintro (h|h)
    · obtain ⟨l,hl,e⟩ := reg (s := dst) h
      rw [da, Slice.at_eq_at] at e
      omega
    contradiction
  refine ⟨r,v,run,hv,st.frame.trans (hf.mono ?_),?_,?_⟩
  · rintro l (h|h)
    · exact sub l h
    contradiction
  · intro i hi
    by_cases earlier : i < k
    · exact (keep i (by omega) (.inl earlier)).trans (st.written i earlier)
    let m := (i-k)/2
    have hm : m < n := by unfold m; omega
    have eq := sourceEq a st (by omega) (i := j+m) (by omega)
    obtain ⟨x,y⟩ := out.pairs m (by omega)
    simp only [get, da, sa] at x y
    unfold get at eq
    rw [eq] at x y
    obtain ⟨first,second⟩ := layout m hm
    rcases (show i = k+2*m ∨ i = k+(2*m+1) by unfold m; omega) with e|e
    · rw [e,expected,first]; exact x
    · rw [e,expected,second]; exact y
  · intro i hi ge
    refine Eq.trans ?_ (st.tail i hi (by omega))
    by_cases outside : finish ≤ i
    · exact keep i hi (.inr outside)
    have h := out.tail (i-k) (by omega) (by omega)
    simpa only [get, da, Nat.add_sub_of_le (show k ≤ i by omega)] using h

theorem val36 : (BitVec.ofNat 64 36).toInt = 36 := rfl
theorem val0 : (BitVec.ofNat 64 0).toInt = 0 := rfl

theorem lengths (s : Buf) : (word s.size == BitVec.ofNat 64 16) = true ↔ s.size = 16 := by
  rw [beq_iff_eq]
  exact GV.Automation.wordInj (fits s) (by decide : 16 < wordLimit)

theorem preSafe (w : World) (d s : Buf) : safe (program.spec.pre w (d,s,())) := by
  simp only [program, safe_both, eval_both, Bool.and_eq_true, safe, eval, indices,
    element, lift2, true_and, and_true, size_signed, decide_eq_true_eq, val36,
    Int.ofNat_eq_coe, Int.toNat_natCast]
  have := fits s
  refine ⟨fun _ => trivial, fun _ i hi j hj => ?_⟩
  rw [signed_word (by omega), signed_word (by omega)]
  omega

theorem start (hw : w.valid) (h : program.spec.borrow w (d,s,()))
    (pre : eval (program.spec.pre w (d,s,())) = true) : Input w d s := by
  simp only [program, eval_both, Bool.and_eq_true, eval, indices, lift2, element,
    size_signed, decide_eq_true_eq, val36, lengths, Int.ofNat_eq_coe, Int.toNat_natCast,
    if_true, Bool.not_eq_true', beq_eq_false_iff_ne] at pre
  have := fits s
  refine ⟨hw, by omega, pre.1.1, Slice.writes_whole (fun _ hl => h.2 _ (.inl hl)),
    Slice.reads_whole (fun _ hl => h.1 _ (.inr (.inl hl))), ?_⟩
  intro i hi j hj
  have neq := pre.2 i hi j hj
  rw [signed_word (by omega), signed_word (by omega), Int.toNat_natCast, Int.toNat_natCast] at neq
  exact neq

def offset (i : Nat) := 2*i + (if i < 4 then 0 else if i < 6 then 1 else if i < 8 then 2 else if i < 10 then 3 else 4)

theorem position {i : Nat} (hi : i < 16) :
    eval («def.offset» (word i)) = word (offset i) ∧ offset i + 1 < 36 ∧
    slot (offset i) = some (i,true) ∧ slot (offset i + 1) = some (i,false) := by
  have h : ∀ i, i < 16 → eval («def.offset» (word i)) = word (offset i) ∧
      offset i + 1 < 36 ∧ slot (offset i) = some (i,true) ∧
      slot (offset i + 1) = some (i,false) := by decide +kernel
  exact h i hi

theorem lowerSafe (x : Byte) : safe («def.lower» x) := by simp [«def.lower», safe]
theorem offsetSafe (x : Word) : safe («def.offset» x) := by simp [«def.offset», safe]

theorem snapshot {text : Bytes} {i : Nat} (hi : i < text.length) :
    safe (byteAt text (↑i)) ∧ eval (byteAt text (↑i)) = text[i] := by
  simp [byteAt, safe, eval, List.getD, hi]

theorem safeGet {s : Buf} {i : Nat} (hi : i < s.size) (pos : 0 < w.own (s.at i)) :
    safe (Mem.read w s (↑i)) := by simp [Mem.read, safe, hi, pos]

set_option maxHeartbeats 1500000 in
theorem finish (a : Input w d s) (st : Done w d s 36 v) :
    claim (program.spec.post w (d,s,()) () v) := by
  simp only [program, «def.formatted», claim_both, claimImpl, claimBind, claimIndices, claimPure, safe, eval,
    true_and, decide_eq_true_eq, beq_iff_eq, size_signed, val36, val0]
  have space := a.space
  have cap := d.fits.1
  have df := fits d
  have ss := a.size
  let out := eval (subslice d 0 36)
  have size : out.size = 36 := viewSize (lo := 0) (hi := 36) (by decide) space
  have loc : ∀ i, out.at i = d.at i := by
    intro i
    simpa using viewAt (b := d) (lo := 0) (hi := 36) (by decide) space i
  have sub : safe (subslice d 0 36) := safe_subslice _ _ _ |>.mpr (by omega)
  have bytes : safe (byteString v out) := by
    simp only [byteString, safe, loc, size]
    exact fun i hi => st.frame.keeps_own a.valid (a.full i (by omega)).1
  let text := eval (byteString v out)
  have len : text.length = 36 := by simp [text, byteString, eval, size]
  have atPos (i : Nat) (hi : i < 36) :
      safe (byteAt text (↑i)) ∧ eval (byteAt text (↑i)) = expected w s i := by
    obtain ⟨ok,eq⟩ := snapshot (text := text) (i := i) (by omega)
    refine ⟨ok,eq.trans ?_⟩
    rw [← st.written i hi]
    simp [text, byteString, eval, get, loc]
  refine ⟨⟨⟨sub, bytes⟩, ⟨⟨⟨⟨congrArg word len, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact atPos 8 (by decide)
  · exact atPos 13 (by decide)
  · exact atPos 18 (by decide)
  · exact atPos 23 (by decide)
  · intro i hi
    obtain ⟨eq,ok,h₁,h₂⟩ := position (i := i) (by omega)
    obtain ⟨p,x⟩ := atPos (offset i) (by omega)
    obtain ⟨q,y⟩ := atPos (offset i+1) ok
    rw [expected,h₁] at x
    rw [expected,h₂] at y
    simp only [eq, nextWord, signed_word (n := i) (by omega),
      signed_word (n := offset i) (by omega), signed_word (n := offset i+1) (by omega), readVal]
    -- The source kept its value.
    rw [sourceEq a st (by decide) hi]
    have readOK := safeGet hi (st.frame.keeps_own a.valid (a.pos i hi))
    exact ⟨⟨⟨offsetSafe _,p⟩,⟨⟨readOK,by decide⟩,lowerSafe _⟩,x⟩,
      ⟨⟨offsetSafe _,trivial⟩,q⟩,⟨⟨readOK,by decide⟩,lowerSafe _⟩,y⟩
  · intro i hi
    rw [signed_word (by omega), readVal, readVal]
    intro ge
    have pos := (a.full i hi).1
    exact ⟨safeGet hi (st.frame.keeps_own a.valid pos),safeGet hi pos,st.tail i hi (by omega)⟩

theorem canDash (a : Input w d s) (st : Done w d s k u) (hk : k < 36) :
    u.full (d.at k) :=
  st.frame.keeps_full a.valid (a.full k (Nat.lt_of_lt_of_le hk a.space))

end UUIDProof

open UUIDProof

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem verified : TotalCorrect program := by
  rintro w ⟨d,s,⟨⟩⟩ o hw loan ⟨calls,_⟩
  refine ⟨preSafe w d s, fun pre => ?_⟩
  have a := start hw loan pre
  have size := a.size
  have space := a.space
  have dc := d.fits.1
  have sc := s.fits.1
  have init : Done w d s 0 w :=
    ⟨hw, Frame.refl _ _, fun _ h => by omega, fun _ _ _ => rfl⟩
  obtain ⟨_,v8,run8,st8⟩ := block a calls init 0 4 d.size
    (by decide) (by omega) (by omega) (by omega) (by decide)
  refine Finishes.call ?_ run8 ?_
  · simp [lift2, safe, eval] <;> omega
  refine Finishes.store ?_ (by simp [safe,lift1]) (canDash a st8 (by decide)) ?_
  · simp [safe, eval, element] <;> omega
  refine Finishes.bind trivial ?_
  have sep8 := dash a st8 (by decide) (by decide)
  obtain ⟨_,v13,run13,st13⟩ := block a calls sep8 4 2 13
    (by decide) (by omega) (by omega) (by omega) (by decide)
  refine Finishes.call ?_ run13 ?_
  · simp [lift2, safe, eval] <;> omega
  refine Finishes.store ?_ (by simp [safe,lift1]) (canDash a st13 (by decide)) ?_
  · simp [safe, eval, element] <;> omega
  refine Finishes.bind trivial ?_
  have sep13 := dash a st13 (by decide) (by decide)
  obtain ⟨_,v18,run18,st18⟩ := block a calls sep13 6 2 18
    (by decide) (by omega) (by omega) (by omega) (by decide)
  refine Finishes.call ?_ run18 ?_
  · simp [lift2, safe, eval] <;> omega
  refine Finishes.store ?_ (by simp [safe,lift1]) (canDash a st18 (by decide)) ?_
  · simp [safe, eval, element] <;> omega
  refine Finishes.bind trivial ?_
  have sep18 := dash a st18 (by decide) (by decide)
  obtain ⟨_,v23,run23,st23⟩ := block a calls sep18 8 2 23
    (by decide) (by omega) (by omega) (by omega) (by decide)
  refine Finishes.call ?_ run23 ?_
  · simp [lift2, safe, eval] <;> omega
  refine Finishes.store ?_ (by simp [safe,lift1]) (canDash a st23 (by decide)) ?_
  · simp [safe, eval, element] <;> omega
  refine Finishes.bind trivial ?_
  have sep23 := dash a st23 (by decide) (by decide)
  obtain ⟨_,v36,run36,st36⟩ := block a calls sep23 10 6 d.size
    (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [show 10+6 = s.size by omega] at run36
  refine Finishes.call ?_ run36 ?_
  · simp [lift2, safe, eval] <;> omega
  exact Finishes.done trivial ⟨finish a st36, st36.frame.mono (fun _ h => Or.inl h), st36.valid⟩
