import Heap

open GV GV.Heap

private def none₀ : Know := ⟨[], [], [], []⟩

-- x := &Item{}; p := new(int); x.P = p; fmt.Sprint(x); _ = *x.P
-- The read-only call cannot write x.P, so the load is non-nil.
private def readOnly : List Instr :=
  [.alloc 1 1, .alloc 2 0, .store 1 0 2, .readCall 3, .load 4 1 0, .deref 4]

example : check none₀ readOnly = true := by decide
example : Safe none₀.holds readOnly := sound (by decide)

-- A call that may write x.P loses the fact.
private def written : List Instr :=
  [.alloc 1 1, .alloc 2 0, .store 1 0 2, .writeCall 3, .load 4 1 0, .deref 4]

example : check none₀ written = false := by decide

-- The rejection is faithful: a call that clears memory makes it fault.
private def start : State := ⟨fun _ => 0, fun _ => 0, fun _ => 2, fun _ => 0, 1⟩
private def clearing : Env := ⟨fun _ => 0, fun _ _ => 0⟩

example : (run clearing 0 start written).isSome = false := by decide
example : (run clearing 0 start readOnly).isSome = true := by decide

-- Writing needs the full share. A caller lent half of p.f cannot store.
private def lent : Know := ⟨[1, 2], [(1, 0)], [], []⟩
example : check lent [.store 1 0 2] = false := by decide
private def half : State := ⟨fun _ => 0, fun l => if l = (5, 0) then 1 else 0, fun _ => 2,
  fun r => if r = 1 then 5 else if r = 2 then 7 else 0, 8⟩
example : (run clearing 0 half [.store 1 0 2]).isSome = false := by decide
example : (run clearing 0 half [.load 3 1 0]).isSome = true := by decide

-- Reading needs a positive share.
example : check ⟨[1], [], [], []⟩ [.load 2 1 0] = false := by decide

-- Two registers can alias. A store through one invalidates what the other
-- knows about the same field, but not about other fields.
private def aliasing : Know := ⟨[1, 2, 3], [(1, 0), (2, 0), (2, 1)], [(1, 0)], [(2, 0), (2, 1)]⟩
example : check aliasing [.store 1 0 0, .load 4 2 0, .deref 4] = false := by decide
example : check aliasing [.store 1 0 0, .load 4 2 1, .deref 4] = true := by decide
private def shared : State := ⟨fun _ => 9, fun l => if l.1 = 5 then 2 else 0, fun _ => 2,
  fun r => if r = 1 ∨ r = 2 then 5 else if r = 3 then 1 else 0, 6⟩
example : (run clearing 0 shared [.store 1 0 0, .load 4 2 0, .deref 4]).isSome = false := by decide

-- Allocation gives a fresh object, so earlier facts survive it.
example : check none₀ [.alloc 1 1, .alloc 2 0, .store 1 0 2, .alloc 3 1, .load 4 1 0, .deref 4] = true := by
  decide

-- Reassigning the pointer register forgets its facts.
example : check none₀ [.alloc 1 1, .alloc 2 0, .store 1 0 2, .havoc 1, .load 4 1 0] = false := by decide
-- Zero-valued fields start nil.
example : check none₀ [.alloc 1 1, .load 2 1 0, .deref 2] = false := by decide

open Lean in
run_cmd do
  let axioms ← collectAxioms ``GV.Heap.sound
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "disallowed proof dependency {ax}"
