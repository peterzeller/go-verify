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
private def lent : Know := ⟨[1, 2], [(1, 0)], [], [], []⟩
example : check lent [.store 1 0 2] = false := by decide
private def half : State := ⟨fun _ => 0, fun l => if l = (5, 0) then 1 else 0, fun _ => 2,
  fun r => if r = 1 then 5 else if r = 2 then 7 else 0, 8⟩
example : (run clearing 0 half [.store 1 0 2]).isSome = false := by decide
example : (run clearing 0 half [.load 3 1 0]).isSome = true := by decide

-- Reading needs a positive share.
example : check ⟨[1], [], [], [], []⟩ [.load 2 1 0] = false := by decide

-- Two registers can alias. A store through one invalidates what the other
-- knows about the same field, but not about other fields.
private def aliasing : Know := ⟨[1, 2, 3], [(1, 0), (2, 0), (2, 1)], [(1, 0)], [(2, 0), (2, 1)], []⟩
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

-- A program of one function without parameters.
private def solo (prog : Prog) (inv : List Know) : Bool := checkAll [prog] [⟨0, none₀, none₀⟩] [inv]

-- x := &Item{P: new(int)}; for cond() { fmt.Sprint(x); _ = *x.P }
private def holding : Know := ⟨[1, 2], [(1, 0)], [(1, 0)], [(1, 0)], []⟩
private def loop (call : Instr) : Prog := [
  ⟨[.alloc 1 1, .alloc 2 0, .store 1 0 2], .goto 1⟩,
  ⟨[.havoc 3], .branch 3 2 3⟩,
  ⟨[call, .load 5 1 0, .deref 5], .goto 1⟩,
  ⟨[], .ret 0⟩]
private def loopInv : List Know := [none₀, holding, holding, none₀]

example : solo (loop (.readCall 4)) loopInv = true := by decide
example : Faultless [loop (.readCall 4)] [⟨0, none₀, none₀⟩] :=
  programSound (invs := [loopInv]) (by decide)
-- A writing call in the body breaks the invariant on the back edge.
example : solo (loop (.writeCall 4)) loopInv = false := by decide
-- So does an invariant that claims more than the entry establishes.
private def overclaim : Know := ⟨[1, 2, 9], [(1, 0)], [(1, 0)], [(1, 0)], []⟩
example : solo (loop (.readCall 4)) [none₀, overclaim, holding, none₀] = false := by decide

-- The rejection is faithful: when the call clears memory, the first
-- iteration reaches a nil dereference.
private def taking : Env := ⟨fun _ => 1, fun _ _ => 0⟩
private theorem startWF : start.WF := ⟨by decide, fun _ => Nat.le_refl 2, fun _ _ => rfl⟩
example : ¬ Faultless [loop (.writeCall 4)] [⟨0, none₀, none₀⟩] := by
  intro hF
  obtain ⟨_, hAll⟩ := hF 0 _ _ rfl rfl taking start 0 startWF ⟨nofun, nofun, nofun, nofun, nofun⟩
  have r0 := Exec.init (cs := [⟨0, none₀, none₀⟩]) (e := taking) (s0 := start) (t0 := 0)
    (g := 0) (fs := [loop (.writeCall 4)]) rfl rfl
  have r1 := Exec.step (Exec.step (Exec.step r0 rfl) rfl) rfl
  have r2 := Exec.jump r1 rfl rfl rfl rfl
  have r3 := Exec.jump (Exec.step r2 rfl) rfl rfl rfl rfl
  have r4 := Exec.step (Exec.step r3 rfl) rfl
  have hRuns := ((hAll _ r4).1 _ _ rfl).2 (by intro _ _ _ h; cases h)
  revert hRuns
  decide

-- if p != nil { _ = *p }
private def guarded (yes no : List Instr) : Prog := [⟨[], .branch 1 1 2⟩, ⟨yes, .ret 0⟩, ⟨no, .ret 0⟩]
private def guardedInv : List Know := [none₀, ⟨[1], [], [], [], []⟩, none₀]
example : solo (guarded [.deref 1] []) guardedInv = true := by decide
example : solo (guarded [] [.deref 1]) guardedInv = false := by decide

-- Both branches build x with a non-nil field; the phi joins them.
private def joined (other : List Instr) : Prog := [
  ⟨[.havoc 1], .branch 1 1 2⟩,
  ⟨[.alloc 5 1, .alloc 2 0, .store 5 0 2, .move 7 5], .goto 3⟩,
  ⟨[.alloc 6 1] ++ other ++ [.move 7 6], .goto 3⟩,
  ⟨[.load 8 7 0, .deref 8], .ret 0⟩]
private def joinedInv : List Know := [none₀, none₀, none₀, ⟨[7], [(7, 0)], [], [(7, 0)], []⟩]
example : solo (joined [.alloc 2 0, .store 6 0 2]) joinedInv = true := by decide
-- One branch leaves the field nil.
example : solo (joined []) joinedInv = false := by decide

-- A jump to a missing block is rejected.
example : solo [⟨[], .goto 4⟩] [none₀] = false := by decide

/-! Calls between local functions -/

-- main: x := &Item{P: new(int)}; peek(x); _ = *x.P
private def main (callee : Nat) : Prog :=
  [⟨[.alloc 1 1, .alloc 2 0, .store 1 0 2, .call 3 callee [1], .load 4 1 0, .deref 4], .ret 0⟩]
private def mainC : Contract := ⟨0, none₀, none₀⟩

-- peek(p) reads p.P. Its contract lends a read share.
private def peek : Prog := [⟨[.load 1 0 0], .ret 0⟩]
private def peekC : Contract := ⟨1, ⟨[0], [(0, 0)], [], [], []⟩, none₀⟩
example : checkAll [main 1, peek] [mainC, peekC] [[none₀], [peekC.pre]] = true := by decide
example : Faultless [main 1, peek] [mainC, peekC] :=
  programSound (invs := [[none₀], [peekC.pre]]) (by decide)

-- clear(p) writes p.P. The caller loses its fact about the field.
private def clear : Prog := [⟨[.store 0 0 9], .ret 0⟩]
private def clearC : Contract := ⟨1, ⟨[0], [(0, 0)], [(0, 0)], [], []⟩, none₀⟩
example : checkAll [main 1, clear] [mainC, clearC] [[none₀], [clearC.pre]] = false := by decide

-- The rejection is faithful: clear stores nil, so main faults after it.
example : ¬ Faultless [main 1, clear] [mainC, clearC] := by
  intro hF
  obtain ⟨_, hAll⟩ := hF 0 _ _ rfl rfl clearing start 0 startWF ⟨nofun, nofun, nofun, nofun, nofun⟩
  have r0 := Exec.init (cs := [mainC, clearC]) (e := clearing) (s0 := start) (t0 := 0)
    (g := 0) (fs := [main 1, clear]) rfl rfl
  have r1 := Exec.step (Exec.step (Exec.step r0 rfl) rfl) rfl
  have r2 := Exec.call r1 rfl (Exec.ret (prog := clear) (blk := ⟨[.store 0 0 9], .ret 0⟩)
    (Exec.step (Exec.init (g := 1) (prog := clear) rfl rfl) rfl) rfl rfl rfl)
  have r3 := Exec.step r2 rfl
  have hRuns := ((hAll _ r3).1 _ _ rfl).2 (by intro _ _ _ h; cases h)
  revert hRuns
  decide

-- A callee whose contract only lends a read share cannot write.
example : checkAll [main 1, clear] [mainC, peekC] [[none₀], [peekC.pre]] = false := by decide
-- A caller cannot lend what it does not hold: here p is a parameter it
-- received without any share.
private def relay : Prog := [⟨[.call 1 1 [0]], .ret 0⟩]
private def bare : Know := ⟨[0], [], [], [], []⟩
example : checkAll [relay, peek] [⟨1, bare, none₀⟩, peekC] [[bare], [peekC.pre]] = false := by
  decide
-- With a read share in its own contract it can pass one on.
example : checkAll [relay, peek] [peekC, peekC] [[peekC.pre], [peekC.pre]] = true := by decide

-- A constructor returns a fresh object with a non-nil field; the caller
-- receives the full share.
private def make (fill : List Instr) : Prog := [⟨[.alloc 0 1] ++ fill, .ret 0⟩]
private def makeC : Contract := ⟨0, none₀, ⟨[0], [(0, 0)], [(0, 0)], [(0, 0)], []⟩⟩
private def user : Prog := [⟨[.call 1 1 [], .load 2 1 0, .deref 2, .store 1 0 2], .ret 0⟩]
example : checkAll [user, make [.alloc 1 0, .store 0 0 1]] [mainC, makeC] [[none₀], [none₀]] = true := by
  decide
-- A constructor that leaves the field nil breaks its postcondition.
example : checkAll [user, make []] [mainC, makeC] [[none₀], [none₀]] = false := by decide

-- p and q may alias. Writing p's field 0 loses what q knows about field
-- 0, but not about field 1.
private def both : Contract := ⟨2, ⟨[0, 1], [(0, 0), (1, 0), (1, 1)], [(0, 0)], [(1, 0), (1, 1)], []⟩, none₀⟩
private def aliasUser (f : Nat) : Prog := [⟨[.call 2 1 [0], .load 3 1 f, .deref 3], .ret 0⟩]
example : checkAll [aliasUser 0, clear] [both, clearC] [[both.pre], [clearC.pre]] = false := by decide
example : checkAll [aliasUser 1, clear] [both, clearC] [[both.pre], [clearC.pre]] = true := by decide

/-! Integers and bounds -/

-- n := len(s); for i := 0; i < n; i++ { _ = s[i] }
-- Block 1 is the loop head with invariant 0 ≤ i and 0 ≤ n ≤ maxInt.
private def counted (strict : Bool) : Prog := [
  ⟨[.len 1, .const 2 0, .move 3 2, .derive (.lo 3 0)], .goto 1⟩,
  ⟨[.cmp 4 3 1 strict], .branch 4 2 3⟩,
  ⟨[.bound 3 1, .derive (.hi 3 (maxInt - 1)), .addc 5 3 1, .derive (.lo 5 0), .move 3 5,
    .derive (.lo 3 0)], .goto 1⟩,
  ⟨[], .ret 0⟩]
private def head : Know := ⟨[], [], [], [], [.lo 1 0, .hi 1 maxInt, .lo 3 0]⟩
private def body : Know := ⟨[], [], [], [], [.lo 1 0, .hi 1 maxInt, .lo 3 0, .le 3 1 1]⟩
example : solo (counted true) [none₀, head, body, none₀] = true := by decide
-- With i <= n the index may equal the length.
private def bodyLe : Know := ⟨[], [], [], [], [.lo 1 0, .hi 1 maxInt, .lo 3 0, .le 3 1 0]⟩
example : solo (counted false) [none₀, head, bodyLe, none₀] = false := by decide
example : solo (counted false) [none₀, head, body, none₀] = false := by decide

-- The rejection is faithful: an empty slice faults at s[0].
private def empty : Env := ⟨fun _ => 0, fun _ _ => 0⟩
example : (run empty 0 start [.len 1, .const 2 0, .bound 2 1]).isSome = false := by decide
example : check none₀ [.len 1, .const 2 0, .bound 2 1] = false := by decide

-- A negative index is rejected, and a constant one within a constant
-- length is accepted.
example : check none₀ [.const 1 (-1), .const 2 3, .bound 1 2] = false := by decide
example : check none₀ [.const 1 2, .const 2 3, .derive (.le 1 2 1), .bound 1 2] = true := by decide

-- i + 1 wraps at the largest int, so the sum keeps no facts there.
example : wrap (maxInt + 1) = minInt := by decide
example : check none₀ [.const 1 maxInt, .addc 2 1 1, .derive (.lo 2 0)] = false := by decide
example : check none₀ [.const 1 5, .addc 2 1 1, .derive (.lo 2 6)] = true := by decide

-- s[lo:] needs 0 ≤ lo ≤ len(s); s[lo:hi] needs hi ≤ cap(s), which is at
-- least len(s).
example : check none₀ [.len 1, .const 2 0, .within 2 1] = true := by decide
example : check none₀ [.len 1, .const 2 1, .within 2 1] = false := by decide
example : (run empty 0 start [.len 1, .const 2 1, .within 2 1]).isSome = false := by decide
example : check none₀ [.len 1, .above 2 1, .const 3 0, .within 3 1, .within 1 2] = true := by
  decide
-- The capacity bounds the length from above, never from below.
example : check none₀ [.len 1, .above 2 1, .within 2 1] = false := by decide

-- A divisor known to be non-zero passes the same check as a pointer.
example : check none₀ [.const 1 2, .deref 1] = true := by decide
example : check none₀ [.const 1 (-3), .deref 1] = true := by decide
example : check none₀ [.const 1 0, .deref 1] = false := by decide
example : (run empty 0 start [.const 1 0, .deref 1]).isSome = false := by decide

open Lean in
run_cmd do
  let axioms ← collectAxioms ``GV.Heap.sound
  let axioms := axioms ++ (← collectAxioms ``GV.Heap.programSound)
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "disallowed proof dependency {ax}"
