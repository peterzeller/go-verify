import GoVerify

open GV

-- Two slices of one array overlap at (7, 1). Shares are measured in quarters.
private def ledger : Ledger := ⟨fun _ => 4, fun _ => Nat.zero_lt_succ 3, fun _ => 0⟩
private def left : Shares := fun a => if a = (7, 0) ∨ a = (7, 1) then 2 else 0
private def right : Shares := fun a => if a = (7, 1) ∨ a = (7, 2) then 2 else 0
private def combined : Shares := fun a => left a + right a

example : Join ledger left right combined := by
  have hValid : Valid ledger combined := by
    intro a
    have hLeft : left a ≤ 2 := by simp [left, apply_ite (· ≤ 2)]
    have hRight : right a ≤ 2 := by simp [right, apply_ite (· ≤ 2)]
    exact Nat.add_le_add hLeft hRight
  exact ⟨hValid, fun _ => rfl⟩

example : ¬ ∃ total, Join ledger (fun _ => 3) right total := by
  rintro ⟨total, hValid, hSum⟩
  have hCapacity : total (7, 1) ≤ 4 := hValid (7, 1)
  have hExcess : 3 + 2 = total (7, 1) := hSum (7, 1)
  omega

example : ¬ Join ledger left right left := by
  intro hJoin
  have hImpossible : 2 + 2 = (2 : Nat) := hJoin.2 (7, 1)
  contradiction

example : (word (2 ^ 64 - 1)).toInt < (word 0).toInt := by decide
example : (word (wordLimit - 1) + 1).toInt = -wordLimit := by decide
example : (word (wordLimit - 1)).toInt + 1 = wordLimit := by decide

-- Exercise the operational rules directly, without vc or verify.
example (o : Calls) (k : Stack α) : ¬ Finishes o .reject k := by
  intro hRun
  cases hRun

example (o : Calls) : ¬ Finishes o (.ret (.guard False ())) (.halt fun _ => True) := by
  intro hRun
  cases hRun with
  | done hSafe _ => exact hSafe

private def p : GV.Ref Word := ⟨7, false, 1⟩

example : safe (deref ⟨ledger, left, fun _ n => n⟩ p) := by simp [safe, deref, p, left]

example : ¬ safe (setRef ⟨ledger, left, fun _ n => n⟩ p 2) := by
  simp [safe, setRef, p, left, ledger, World.full]

example (o : Calls) :
    Finishes o (.ret (setRef ⟨ledger, fun _ => 4, fun _ n => n⟩ p 2))
      (.halt fun q => q.contents = 2 ∧ q.sameView p) := by
  let update := setRef ⟨ledger, fun _ => 4, fun _ n => n⟩ p 2
  have hSafe : safe update := by simp [update, safe, setRef, p, ledger, World.full]
  have hPost : (eval update).contents = 2 ∧ (eval update).sameView p := by
    simp [update, eval, setRef, GV.Ref.sameView]
  exact .done hSafe hPost
-- Reuse needs the next slot even when all visible elements are writable.
private def room : Slice Word := ⟨[9, 3, 5, 7], 7, 1, 1, 2, false, false, by decide⟩
private def prefixOnly : World :=
  ⟨ledger, fun a => if a = (7, 1) then 4 else 0, fun _ n => n⟩
private def full : World := ⟨ledger, fun _ => 4, fun _ n => n + 2⟩

example : Slice.writable prefixOnly room := by
  intro i h
  have hZero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  subst i
  decide

example : ¬ room.writeRegion prefixOnly 0 2 := by
  intro hAccess
  have hSlot : (prefixOnly.forSlice false).full (7, 2) := hAccess 1 (by decide) (by decide)
  exact (by decide : ¬ (prefixOnly.forSlice false).full (7, 2)) hSlot

-- A caller can retain half the prefix share while lending all of the
-- spare slot. A second reader of that slot would exceed the ledger.
private def loan : World :=
  ⟨ledger, fun a => if a = (7, 2) then 4 else 2, fun _ n => n⟩
private def retained : Shares := fun a => if a = (7, 2) then 0 else 2

example : Join ledger loan.own retained full.own := by
  have hValid : Valid ledger full.own := fun _ => Nat.le_refl 4
  have hSum : ∀ a, loan.own a + retained a = full.own a := by
    intro a
    by_cases h : a = (7, 2) <;> simp [h, loan, retained, full]
  exact ⟨hValid, hSum⟩

private def tail : Slice Word := {room with offset := 2, capacity := 1, fits := by decide}

example (caller total : Shares) (hJoin : Join ledger caller loan.own total) :
    ¬ tail.borrow ⟨ledger, caller, fun _ n => n⟩ := by
  intro hBorrow
  have hRead : 0 < caller (7, 2) := hBorrow 0 (by decide)
  have hLess : (4 : Nat) < 4 := noDoubleWrite hJoin (7, 2) hRead
  exact Nat.lt_irrefl 4 hLess

example : room.borrow loan ∧ room.writeRegion loan 1 2 ∧ safe (appendOne loan 16 32 0 room 8) := by
  have hRead : room.borrow loan := by
    simp [Slice.borrow, loan, World.forSlice, room]
  have hWrite : room.writeRegion loan 1 2 := by
    intro i hLo hHi
    have hIndex : i = 1 := by omega
    subst i
    decide
  have hAppend : safe (appendOne loan 16 32 0 room 8) := by
    simp [safe, appendOne, loan, World.forSlice, World.full, ledger, room]
  exact ⟨hRead, hWrite, hAppend⟩

example : ¬ safe (appendOne prefixOnly 16 32 0 room 8) := by
  intro hSafe
  have hSlot : (prefixOnly.forSlice false).full (7, 2) := hSafe.1.2.1 (by decide)
  exact (by decide : ¬ (prefixOnly.forSlice false).full (7, 2)) hSlot

example : safe (appendOne full 16 32 0 room 8) := by
  simp [safe, appendOne, full, World.forSlice, World.full, ledger, room]

example : (room.afterAppend 8).sameView room ∧
    (room.afterAppend 8).backing = [9, 3, 8, 7] ∧
    (Slice.push full 16 0 room 8).backing = [9, 3, 8, 7] := by decide

-- A full, offset view copies only its visible elements. A read share is
-- enough on this path and the new storage does not inherit that restriction.
private def tight : Slice Word := {room with capacity := 1, fits := by decide}

example : safe (appendOne ⟨ledger, left, fun _ n => n⟩ 16 32 0 tight 8) := by
  simp [safe, appendOne, tight, room, World.forSlice, left]

example : (tight.afterAppend 8).backing = room.backing ∧
    (Slice.push full 16 0 tight 8).backing = [3, 8, 0, 0] ∧
    (Slice.push full 16 0 tight 8).fresh = true := by decide

example (w : World) : safe (setSlice w (Slice.push full 16 0 tight 8) 1 4) := by
  have hOwned : (Slice.push full 16 0 tight 8).fresh = true := by decide
  have hBound : (1 : Int).toNat < (Slice.push full 16 0 tight 8).size := by decide
  have hFull : (w.forSlice (Slice.push full 16 0 tight 8).fresh).full
      ((Slice.push full 16 0 tight 8).id, (Slice.push full 16 0 tight 8).offset + 1) := by
    rw [hOwned]
    simp [World.full, Ledger.positive]
  exact ⟨by decide, hBound, hFull⟩

example : ¬ safe (makeSlice 1 32 (0 : Word) (-1) 3) := by simp [makeSlice, safe]
example : ¬ safe (makeSlice 1 32 (0 : Word) 4 3) := by simp [makeSlice, safe]
example : ¬ safe (makeSlice 1 32 (0 : Word) 1 33) := by simp [makeSlice, safe]
