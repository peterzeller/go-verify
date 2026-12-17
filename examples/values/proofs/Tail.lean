import Generated
open GV.Data

private theorem dec {n : Nat} (h : 0 < n) :
    GV.word (n - 1) = GV.word n - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    simp [GV.word, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem verified : TotalCorrect program := by
  verify_values program
  rename_i w a valid access
  intro h
  have le := a.1.fits.1
  have cap : 0 < a.1.capacity := by omega
  unfold subslice
  split
  · simp [wp, dec h, dec cap]
  · omega
