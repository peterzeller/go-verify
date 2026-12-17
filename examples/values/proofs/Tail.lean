import Generated
open GV

private theorem dec {n : Nat} (h : 0 < n) :
    GV.word (n - 1) = GV.word n - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    simp [GV.word, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem verified : TotalCorrect program := by
  go_verify program
  rename_i w a o valid access deps
  intro h
  have le := a.1.fits.1
  have cap : 0 < a.1.capacity := by omega
  unfold subslice
  split
  · simp [safe, eval, dec h, dec cap]
  · omega
