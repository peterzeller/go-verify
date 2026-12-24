import Generated.Decode
open GV
open GV.Mem

set_option maxHeartbeats 4000000

-- The value of a hex digit, as `digit` in the contract states it.
def value (c : BitVec 8) : BitVec 8 :=
  if (↑(48#8).toNat : Int) ≤ ↑c.toNat ∧ (↑c.toNat : Int) ≤ ↑(57#8).toNat then c - 48#8
  else if (↑(65#8).toNat : Int) ≤ ↑c.toNat ∧ (↑c.toNat : Int) ≤ ↑(70#8).toNat then c - 65#8 + 10#8
  else if (↑(97#8).toNat : Int) ≤ ↑c.toNat ∧ (↑c.toNat : Int) ≤ ↑(102#8).toNat then c - 97#8 + 10#8
  else 255#8

def table (c : BitVec 8) : BitVec 8 := List.getD «const.reverseHexTable» c.toNat 0

-- The program looks the value up in a table.
theorem table_value (c : BitVec 8) : table c = value c := by
  have every : ∀ i : Fin 256, table (BitVec.ofFin i) = value (BitVec.ofFin i) := by decide +kernel
  exact every c.toFin

-- Two digits make a byte.
theorem combine (a b : BitVec 8) (ha : ¬(15 : Int) < ↑a.toNat) (hb : ¬(15 : Int) < ↑b.toNat) :
    a.shiftLeft 4 ||| b = 16#8 * a + b := by
  have every : ∀ x y : Fin 16, (BitVec.ofNat 8 x).shiftLeft 4 ||| BitVec.ofNat 8 y =
      16#8 * BitVec.ofNat 8 x + BitVec.ofNat 8 y := by decide +kernel
  simpa using every ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The byte that the loop stores is the value of its two digits.
  case if1_else.if2_else.loop1.inv4 =>
    go_mem_defs
    go_mem_naturals
    go_mem_words
    refine ⟨by go_mem_close, fun k small => ?_⟩
    have high : store1_world.heap (src.at (2 * k)) = loop1_world.heap (src.at (2 * k)) := by go_mem_close
    have low : store1_world.heap (src.at (2 * k + 1)) = loop1_world.heap (src.at (2 * k + 1)) := by
      go_mem_close
    rw [high, low]
    by_cases last : k = i
    · subst last
      have stored : store1_world.heap (dst.at k) = Mem.enc
          ((table (Mem.dec (loop1_world.heap (src.at (2 * k))))).shiftLeft 4 |||
            table (Mem.dec (loop1_world.heap (src.at (2 * k + 1))))) := by
        rw [← store1_world_def]
        go_mem_close
      change ¬(15 : Int) < ↑(table _).toNat at if1
      change ¬(15 : Int) < ↑(table _).toNat at if2
      rw [stored, Mem.dec_enc, combine _ _ if1 if2]
      rw [table_value] at if1 if2
      rw [table_value, table_value]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · change (↑(value _).toNat : Int) < 16
        omega
      · change (↑(value _).toNat : Int) < 16
        omega
    · have kept : store1_world.heap (dst.at k) = loop1_world.heap (dst.at k) := by go_mem_close
      rw [kept]
      exact loop1_inv4.2 k (by omega)
  -- An invalid digit contradicts `validHex(seq(src))`.
  case if1_then.ensures7 =>
    go_mem_defs
    go_mem_naturals
    go_mem_words
    refine ⟨by go_mem_close, .inl (.inr ⟨2 * i, by go_mem_close, ?_⟩)⟩
    go_mem_words
    go_mem_byte
  case if1_else.if2_then.ensures7 =>
    go_mem_defs
    go_mem_naturals
    go_mem_words
    refine ⟨by go_mem_close, .inl (.inr ⟨2 * i + 1, by go_mem_close, ?_⟩)⟩
    go_mem_words
    go_mem_byte
  all_goals go_mem_close
