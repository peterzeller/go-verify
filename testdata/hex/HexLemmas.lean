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

theorem location (ac : Access w a need done u) (hi : i < need a.src.size) :
    safe (slot a.dst i) ∧ u.full (a.dst.at i) ∧ InRegion (region a.dst (need a.src.size)) w (a.dst.at i) :=
  ⟨Nat.lt_of_lt_of_le hi ac.fits, ac.dst i hi, Or.inl ⟨i, hi, rfl⟩⟩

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

end HexProof
