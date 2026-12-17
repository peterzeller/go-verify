import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  rename_i w a o valid access deps
  intro lo hi
  have index : a.2.1.toInt.toNat < a.1.size := by omega
  have full := access _ index
  have cap := a.1.fits.1
  have endBound := a.1.fits.2.1
  have fits : a.1.offset + a.2.1.toInt.toNat < a.1.backing.length := by omega
  rw [List.getElem?_set_self fits]
  exact ⟨⟨lo, index, full.1⟩, ⟨lo, index, full⟩, ⟨lo, index, full.1⟩, rfl⟩
