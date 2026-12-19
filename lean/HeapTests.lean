import Heap

open GV GV.Heap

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

/-! Control flow -/

-- x := &Item{P: new(int)}; for cond() { fmt.Sprint(x); _ = *x.P }
private def holding : Know := ⟨[1, 2], [(1, 0)], [(1, 0)], [(1, 0)]⟩
private def loop (call : Instr) : Prog := [
  ⟨[.alloc 1 1, .alloc 2 0, .store 1 0 2], .goto 1⟩,
  ⟨[.havoc 3], .branch 3 2 3⟩,
  ⟨[call, .load 5 1 0, .deref 5], .goto 1⟩,
  ⟨[], .ret⟩]
private def loopInv : List Know := [none₀, holding, holding, none₀]

example : checkProg (loop (.readCall 4)) loopInv none₀ = true := by decide
example : Faultless (loop (.readCall 4)) none₀.holds := progSound (inv := loopInv) (by decide)
-- A writing call in the body breaks the invariant on the back edge.
example : checkProg (loop (.writeCall 4)) loopInv none₀ = false := by decide
-- So does an invariant that claims more than the entry establishes.
private def overclaim : Know := ⟨[1, 2, 9], [(1, 0)], [(1, 0)], [(1, 0)]⟩
example : checkProg (loop (.readCall 4)) [none₀, overclaim, holding, none₀] none₀ = false := by
  decide

-- The rejection is faithful: when the call clears memory, the first
-- iteration reaches a nil dereference.
private def taking : Env := ⟨fun _ => 1, fun _ _ => 0⟩
private theorem startWF : start.WF := ⟨by decide, fun _ => Nat.zero_lt_two, fun _ _ => rfl⟩
example : ¬ Faultless (loop (.writeCall 4)) none₀.holds := by
  intro hF
  obtain ⟨_, hAll⟩ := hF taking start startWF ⟨nofun, nofun, nofun, nofun⟩
  have r0 := Reach.init (prog := loop (.writeCall 4)) (e := taking) (start := start) rfl
  have r1 := Reach.step (Reach.step (Reach.step r0 rfl) rfl) rfl
  have r2 := Reach.jump r1 rfl rfl rfl
  have r3 := Reach.jump (Reach.step r2 rfl) rfl rfl rfl
  have r4 := Reach.step (Reach.step r3 rfl) rfl
  have hRuns := (hAll _ r4).1 _ _ rfl
  revert hRuns
  decide

-- if p != nil { _ = *p }
private def guarded (yes no : List Instr) : Prog := [⟨[], .branch 1 1 2⟩, ⟨yes, .ret⟩, ⟨no, .ret⟩]
private def guardedInv : List Know := [none₀, ⟨[1], [], [], []⟩, none₀]
example : checkProg (guarded [.deref 1] []) guardedInv none₀ = true := by decide
example : checkProg (guarded [] [.deref 1]) guardedInv none₀ = false := by decide

-- Both branches build x with a non-nil field; the phi joins them.
private def joined (other : List Instr) : Prog := [
  ⟨[.havoc 1], .branch 1 1 2⟩,
  ⟨[.alloc 5 1, .alloc 2 0, .store 5 0 2, .move 7 5], .goto 3⟩,
  ⟨[.alloc 6 1] ++ other ++ [.move 7 6], .goto 3⟩,
  ⟨[.load 8 7 0, .deref 8], .ret⟩]
private def joinedInv : List Know := [none₀, none₀, none₀, ⟨[7], [(7, 0)], [], [(7, 0)]⟩]
example : checkProg (joined [.alloc 2 0, .store 6 0 2]) joinedInv none₀ = true := by decide
-- One branch leaves the field nil.
example : checkProg (joined []) joinedInv none₀ = false := by decide

-- A jump to a missing block is rejected.
example : checkProg [⟨[], .goto 4⟩] [none₀] none₀ = false := by decide

open Lean in
run_cmd do
  let axioms ← collectAxioms ``GV.Heap.sound
  let axioms := axioms ++ (← collectAxioms ``GV.Heap.progSound)
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "disallowed proof dependency {ax}"
