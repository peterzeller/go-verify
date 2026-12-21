import Proof.HexLemmas

namespace HexProof
open GV GV.Mem

-- Rules for proving the generated contract expressions. Keep the
-- definedness of the guard even when an implication is vacuous.
theorem claimBind {α : Type} (x : Expr α) (f : α → Expr Bool) :
    claim (.bind x f) ↔ safe x ∧ claim (f (eval x)) := by
  simp only [claim, safe, eval, and_assoc]

theorem claimImpl (p q : Expr Bool) :
    claim (either (.bind p (fun b => .pure (!b))) q) ↔
      safe p ∧ (eval p = true → claim q) := by
  cases h : eval p <;> simp [claim, safe_either, eval_either, safe, eval, h, and_assoc]

theorem claimIndices (s : Buffer) (n : Int) (f : Word → Expr Bool) :
    claim (indices true s n f) ↔
      (0 ≤ n ∧ n.toNat ≤ s.size) ∧ ∀ i, i < n.toNat → claim (f (word i)) := by
  simp only [indices, claim, safe, eval, if_true, decide_eq_true_eq]
  grind

theorem claimPure (b : Bool) : claim (.pure b) ↔ b = true := by simp [claim, safe, eval]

theorem twiceWord (i : Nat) : BitVec.ofNat 64 2 * word i = word (2*i) := by
  simp [word, BitVec.ofNat_mul]

variable {dst : Buffer} {w v : World} {n : Nat}

def Readable (w : World) (s : Buffer) := ∀ i, i < s.size → 0 < w.own (s.at i)

theorem readableDst {r : Loc → Prop} (valid : w.valid) (hf : Frame r w v)
    (loan : ∀ l, Slice.region dst 0 dst.size l → w.full l) :
    Readable w dst ∧ Readable v dst := by
  have pos : Readable w dst := Slice.reads_whole fun l h => (loan l h).1
  refine ⟨pos, fun i hi => ?_⟩
  rw [(hf.2.2.2 _ (World.held valid (pos i hi))).1]
  exact pos i hi

theorem safeGet {s : Buffer} {i : Nat} (p : Readable w s) (h : i < s.size) :
    safe (read w s (↑i)) := by
  simp [Mem.read, safe, p i h, h]

theorem evalGet (w : World) (s : Buffer) (i : Nat) :
    eval (read w s (↑i)) = get w s i := by
  simp [Mem.read, eval, get]

theorem tailEq (fit : n ≤ dst.size) (pw : Readable w dst) (pv : Readable v dst)
    (keep : ∀ i, n ≤ i → i < dst.size → v.heap (dst.at i) = w.heap (dst.at i)) :
    ∀ i, i < dst.size → (word i).toInt ≥ (word n).toInt →
      safe (read v dst (word i).toInt) ∧ safe (read w dst (word i).toInt) ∧
        eval (read v dst (word i).toInt) = eval (read w dst (word i).toInt) := by
  intro i hi
  have := sizeFits dst
  rw [signed_word (by omega), signed_word (by omega)]
  intro h
  exact ⟨safeGet pv hi, safeGet pw hi, by rw [evalGet, evalGet, get, get, keep i (by omega) hi]⟩

end HexProof
