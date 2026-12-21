import Memory

open GV.Mem

/-! The inspection tactics print goals and rename locals. They close
nothing, and the names they give can be used by later steps. -/

/--
info: 2 goals
[1] left: a < b
[2] right: b < c
-/
#guard_msgs in
example (a b c : Nat) (h : a < b) (h' : b < c) : a < b ∧ b < c := by
  constructor
  go_mem_goals
  exact h
  exact h'

/--
info: s1 : Slice Nat
h2 : 0 < s1.size
h3 : s1.size ≤ s1.capacity
⊢ 0 < s1.capacity
(2 unrelated hypotheses hidden)
-/
#guard_msgs in
example : ∀ (s : Slice Nat) (w : World) (_ : w.valid), 0 < s.size → s.size ≤ s.capacity →
    0 < s.capacity := by
  intro _ _ _ _ _
  go_mem_names
  go_mem_goal 1
  exact Nat.lt_of_lt_of_le h2 h3

/--
info: 2 goals
[1] right: b < c
[2] left: a < b
-/
#guard_msgs in
example (a b c : Nat) (h : a < b) (h' : b < c) : a < b ∧ b < c := by
  constructor
  go_mem_pick 2
  go_mem_goals
  exact h'
  exact h
