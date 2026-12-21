import Proof.HexProgram
namespace HexProof
open GV GV.Mem

variable {w u : World} {a : Args} {i done : Nat} {need : Nat → Nat}
  {rel : Nat → Byte → Prop}

theorem sizeFits (s : Buffer) : s.size < wordLimit := Nat.lt_of_le_of_lt s.fits.1 s.fits.2.1

theorem empty : Output w a rel 0 w :=
  ⟨fun _ h => by omega, fun _ _ _ => rfl⟩

def save (u : World) (a : Args) (i : Nat) (b : Byte) :=
  u.write (a.dst.at i) (Mem.enc b)

theorem extend (prev : Output w a rel i u) {b : Byte} (ok : rel i b) :
    Output w a rel (i+1) (save u a i b) := by
  constructor
  · intro k hk
    by_cases h : k = i
    · subst k
      simpa only [get, save, World.write_heap, if_true, Mem.dec_enc]
    · have ne : a.dst.at k ≠ a.dst.at i := by simp [Slice.at, h]
      simpa only [get, save, World.write_heap, if_neg ne] using prev.1 k (by omega)
  · intro k hk hsize
    have ne : a.dst.at k ≠ a.dst.at i := by simp [Slice.at, show k ≠ i by omega]
    simpa only [save, World.write_heap, if_neg ne] using prev.2 k (by omega) hsize

structure Access (w : World) (a : Args) (need : Nat → Nat) (done : Nat) (u : World) : Prop where
  fits : need a.src.size ≤ a.dst.size
  src : ∀ k, k < a.src.size → 0 < u.own (a.src.at k) ∧
    (done ≤ need k → Ordered a need → get u a.src k = get w a.src k)
  dst : ∀ k, k < need a.src.size → u.full (a.dst.at k)

theorem access {post : World → Args → α → World → Prop}
    (valid : w.valid) (loan : (contract need post).borrow w a)
    (space : need a.src.size ≤ a.dst.size)
    (frame : Frame (InRegion (region a.dst (need a.src.size)) w) w u)
    (prev : Output w a rel done u) : Access w a need done u := by
  refine ⟨space, ?_, ?_⟩
  · intro k hk
    have pos := loan.1 (a.src.at k) ⟨k, hk, rfl⟩
    have old := World.held valid pos
    obtain ⟨own, heap⟩ := frame.2.2.2 _ old
    refine ⟨own.symm ▸ pos, fun past order => ?_⟩
    unfold get
    congr 1
    by_cases h : region a.dst (need a.src.size) (a.src.at k)
    · obtain ⟨j, hj, eq⟩ := h
      have later : done ≤ j := Nat.le_of_not_lt fun lt =>
        order k hk j (Nat.lt_of_lt_of_le lt past) eq
      rw [← eq]
      exact prev.2 j later (Nat.lt_of_lt_of_le hj space)
    · exact heap (fun h' => h'.elim h (Nat.not_le.mpr old))
  · intro k hk
    have full := loan.2 (a.dst.at k) ⟨k, hk, rfl⟩
    have same := (frame.2.2.2 _ (World.held valid full.1)).1
    unfold World.full
    rw [same, frame.1]
    exact full

theorem readAt (ac : Access w a need done u) (hi : i < a.src.size) :
    safe (read u a.src i) ∧ eval (read u a.src i) = get u a.src i := by
  have pos := (ac.src i hi).1
  simp only [GV.Mem.read, safe, eval, Int.toNat_natCast, Int.natCast_nonneg, hi, pos,
    true_and]
  rfl

def lookup (table : Bytes) (k : Byte) : Expr Byte := byteAt table k.toNat

theorem location (ac : Access w a need done u) (hi : i < need a.src.size) :
    safe (element a.dst i) ∧ u.full (a.dst.at i) ∧ InRegion (region a.dst (need a.src.size)) w (a.dst.at i) := by
  simp only [element, safe, Int.natCast_nonneg, Int.toNat_natCast, true_and]
  exact ⟨Nat.lt_of_lt_of_le hi ac.fits, ac.dst i hi, Or.inl ⟨i, hi, rfl⟩⟩

theorem lookup_ok {x : Byte} (h : x.toNat < 16) :
    safe (lookup alphabet x) ∧ eval (lookup alphabet x) = lower x.toNat := by
  simp only [lookup, byteAt, safe, eval, Int.toNat_natCast, Int.natCast_nonneg, true_and]
  exact ⟨h, alphabet_ok ⟨_, h⟩⟩

set_option maxRecDepth 4096 in
theorem reverse_lookup (x : Byte) :
    safe (lookup reverseTable x) ∧ (eval (lookup reverseTable x)).toNat = digit x := by
  simp only [lookup, byteAt, safe, eval, Int.toNat_natCast, Int.natCast_nonneg, true_and]
  exact ⟨x.isLt, by simpa using reverse_ok x.toFin⟩

theorem test_claim (p : Prop) : claim (.test p) ↔ p := by
  simp [claim, safe, eval]

theorem test_eval (p : Prop) : eval (.test p) = true ↔ p := by
  simp [eval]


theorem addWord (i j : Nat) : word i + BitVec.ofNat 64 j = word (i+j) := by
  simp [word, BitVec.ofNat_add]

theorem halfIndex {i : Nat} (fit : i < wordLimit) :
    (word i).sdiv (BitVec.ofNat 64 2) = word (i/2) := by
  have msb : (word i).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.sdiv_eq, msb, show (BitVec.ofNat 64 2).msb = false by rfl]
  apply BitVec.eq_of_toNat_eq
  change (word i / word 2).toNat = _
  simp only [BitVec.toNat_udiv, word, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem halfWord (s : Buffer) : (word s.size).sdiv (BitVec.ofNat 64 2) = word (s.size/2) :=
  halfIndex (sizeFits s)

theorem remWord (s : Buffer) : (word s.size).srem (BitVec.ofNat 64 2) = word (s.size%2) := by
  have fit := sizeFits s
  have msb : (word s.size).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.srem_eq, msb, show (BitVec.ofNat 64 2).msb = false by rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, word, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

-- The sidecar borrows the entire destination. The stronger theorem needs
-- only the prefix that the algorithm can write.
theorem within {s : Buffer} {n : Nat} (space : n ≤ s.size) {l : Loc}
    (h : region s n l) : Slice.region s 0 s.size l := by
  obtain ⟨i, hi, rfl⟩ := h
  have nonnil : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; have := s.fits.1; omega
  exact ⟨nonnil, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩

-- A semantic loop rule with a stronger invariant than the sidecar. The
-- generated guard, body, continuation and machine arithmetic are unchanged.
theorem loop {σ α : Type} {t inv : Nat → σ → World → Expr Bool}
    {m : Nat → σ → World → Expr Int} {body : Nat → σ → Cmd (LoopResult σ α)}
    {exit : σ → Cmd α} {o : Calls} {start : World} {region : Loc → Prop}
    {q : α → World → Prop}
    (limit : Nat) (state : Nat → σ) (holds : Nat → World → Prop)
    (valid : start.valid) (initial : holds 0 start)
    {post : α → World → Prop}
    (close : ∀ x v, q x v → Frame region start v → v.valid → post x v)
    (step : ∀ i u, i ≤ limit → Frame (InRegion region start) start u → u.valid →
      holds i u →
      safe (t i (state i) u) ∧
      (eval (t i (state i) u) = true →
        vc o region start u (body i (state i)) (fun r v => match r with
          | .step s => s = state (i+1) ∧ i < limit ∧ holds (i+1) v
          | .stop s => vc o region start v (exit s) q
          | .returned x => q x v)) ∧
      (eval (t i (state i) u) = false → vc o region start u (exit (state i)) q)) :
    Finishes o start (.loop 0 (state 0) t inv m body exit)
      (.halt post) := by
  let k := Stack.halt post
  have finish : ∀ x v, Frame (InRegion region start) start v → v.valid → q x v →
      Finishes o v (.ret (fun _ => .pure x)) k :=
    fun _ _ f valid post => .done trivial (close _ _ post f.ofRegion valid)
  suffices ∀ fuel i u, i + fuel = limit → Frame (InRegion region start) start u →
      u.valid → holds i u → Finishes o u (.loop i (state i) t inv m body exit) k from
    this limit 0 start (by omega) (Frame.refl _ _) valid initial
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i u remaining frame good prev
    obtain ⟨guardOK, enter, leave⟩ := step i u (by omega) frame good prev
    cases h : eval (t i (state i) u) with
    | false => exact .leave guardOK h (GV.Mem.sound _ _ _ _ _ _ _ frame good finish (leave h))
    | true =>
      apply Finishes.enter ⟨guardOK, h⟩
      refine GV.Mem.sound _ _ _ _ _ _ _ frame good ?_ (enter h)
      intro r v f hv hr
      refine Finishes.pop trivial ?_
      cases r with
      | step s =>
        obtain ⟨rfl, lt, next⟩ := hr
        exact ih (fuel-1) (by omega) (i+1) v (by omega) f hv next
      | stop s => exact GV.Mem.sound _ _ _ _ _ _ _ f hv finish hr
      | returned x => exact finish x v f hv hr

end HexProof
