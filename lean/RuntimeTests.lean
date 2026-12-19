import Runtime

open GV GV.Runtime

private def send : Site := ⟨7, [.ne (.reg 1) (.num 0)], .publish 3 (.reg 1)⟩
private def receive : Site := ⟨6, [.fromSlot 3 (.reg 8)], .observe (.deref (.reg 8))⟩
private def access : Site :=
  ⟨4, [.le (.num 0) (.reg 1), .lt (.reg 1) (.reg 2)], .observe (.index (.reg 1) (.reg 2))⟩
private def bounded : Site := ⟨4, [.depthBelow 4000], .call 7⟩
private def code : Code := [
  send, receive, access, bounded,
  ⟨7, [.lt (.num 0) (.reg 2)], .observe (.slice (.num 1) (.reg 2) (.reg 2))⟩,
  ⟨7, [.eq (.reg 2) (.num 1)], .observe (.index (.num 0) (.reg 2))⟩,
  ⟨7, [.le (.num 0) (.reg 1), .lt (.reg 1) (.reg 2)], .again (.decrease (.reg 2) (.reg 1))⟩,
  ⟨7, [], .call 6⟩, ⟨6, [], .nest 4⟩,
  ⟨4, [], .again (.increment (.num 9223372036854775807))⟩,
  ⟨4, [], .again .finite⟩, ⟨4, [], .again .decrement⟩,
  ⟨4, [], .again .halve⟩, ⟨4, [], .again (.external 1)⟩]

theorem checked : TotalCorrect (program code) :=
  GV.Runtime.sound (certified (by decide))

example : ¬ Check.site {send with guards := []} := by decide
example : ¬ Check.site {receive with guards := []} := by decide
example : ¬ Check.site {access with guards := [.lt (.reg 1) (.reg 2)]} := by decide
example : ¬ Check.site {bounded with guards := []} := by decide
example : ¬ Check.site ⟨1, [], .again (.increment (.num 9223372036854775808))⟩ := by decide
example : ¬ Check.site ⟨1, [], .again .unchecked⟩ := by decide

example : ¬ Check.site ⟨7, [.le (.num 0) (.reg 2)], .observe (.slice (.num 1) (.reg 2) (.reg 2))⟩ := by decide
example : ¬ Check.site ⟨7, [.lt (.reg 1) (.reg 2)], .again (.decrease (.reg 2) (.reg 1))⟩ := by decide

example : Check.site ⟨7, [.lt (.reg 1) (.reg 2), .le (.reg 2) (.num 9223372036854775807)],
    .observe (.canIncrement (.reg 1))⟩ := by decide
example : ¬ Check.site ⟨7, [.le (.reg 1) (.num 9223372036854775807)],
    .observe (.canIncrement (.reg 1))⟩ := by decide

private def finalElement : Site :=
  ⟨2, [.lastIndex (.reg 1) (.reg 2), .lt (.num 0) (.reg 2)], .observe (.index (.reg 1) (.reg 2))⟩
example : Check.site finalElement := by decide
example : Check.site {finalElement with guards :=
    [.countdown (.reg 1) (.reg 2), .le (.num 0) (.reg 1)]} := by decide
example : ¬ Check.site {finalElement with guards :=
    [.countdown (.reg 1) (.reg 2), .lt (.num 0) (.reg 2)]} := by decide
example : ¬ Check.site {finalElement with guards := [.lastIndex (.reg 1) (.reg 2)]} := by decide

example : Check.site ⟨1, [], .observe (.make (.num 4) (.num 8) 12)⟩ := by decide
example : ¬ Check.site ⟨1, [], .observe (.make (.num (-1)) (.num 8) 12)⟩ := by decide
example : ¬ Check.site ⟨1, [], .observe (.make (.num 0) (.num 35184372088833) 8)⟩ := by decide
example : Check.site ⟨1, [], .observe (.make (.num maxLen) (.num maxLen) 0)⟩ := by decide
example : ¬ Check.site ⟨1, [], .observe (.extend (.num maxLen) (.num 1) 0)⟩ := by decide
example : Check.site ⟨1, [], .observe (.extend (.num (maxLen - 1)) (.num 1) 0)⟩ := by decide
example : ¬ Check.site ⟨1, [], .observe (.extend (.num 0) (.num 9223372036854775808) 0)⟩ := by decide

example : childDepth ⟨5, 7, 0⟩ 4 = 7 := by decide
example : childDepth ⟨5, 7, 0⟩ 5 = 8 := by decide

private def world : World :=
  ⟨⟨fun _ => 1, fun _ => Nat.zero_lt_succ _, fun _ => 0⟩, fun _ => 1, fun _ n => n⟩
private def bad : Site := ⟨0, [], .observe (.index (.num 0) (.num 0))⟩
private def probe (site : Site) : Input :=
  ⟨fun _ => False, ⟨0, 0, 0⟩, fun _ => ⟨site, fun _ => 0, 0⟩⟩

-- Exhibit an actual execution counterexample, independently of Check.site.
example : ¬ TotalCorrect (program [bad]) := by
  intro hCorrect
  let noneAllowed : Calls := fun _ _ _ _ => none
  have hReady : eval ((program [bad]).spec.pre world (probe bad)) = true := by
    simp only [program, probe, eval, decide_eq_true_eq]
    exact .initial
  have hDeps : imports [bad] world noneAllowed := by
    simp [imports, bad, Action.library]
  have hRun := (hCorrect world (probe bad) noneAllowed (fun _ => Nat.le_refl _) rfl hDeps).2 hReady
  simp only [program, probe] at hRun
  cases hRun with
  | leave _ hExit =>
    simp [eval, running, Enabled, bad] at hExit
  | enter _ step =>
    simp only [action, bad, Action.library] at step
    cases step with
    | pop hSafe => simp [safe, Op.defined, Atom.read] at hSafe

#print axioms checked

-- Slicing up to the length is legal even when the capacity is larger.
example : Check.site ⟨1, [.le (.reg 1) (.reg 2), .le (.reg 2) (.reg 3),
    .le (.num 0) (.reg 1)], .observe (.slice (.num 0) (.reg 1) (.reg 3))⟩ := by decide
example : ¬ Check.site ⟨1, [.le (.reg 2) (.reg 1), .le (.reg 2) (.reg 3),
    .le (.num 0) (.reg 1)], .observe (.slice (.num 0) (.reg 1) (.reg 3))⟩ := by decide

-- Unchecked library preconditions are obligations of the caller.
example : Check.site ⟨1, [.lt (.reg 1) (.reg 2), .le (.num 0) (.reg 1)],
    .observe (.require (.lt (.reg 1) (.reg 2)))⟩ := by decide
example : ¬ Check.site ⟨1, [.le (.reg 1) (.reg 2)],
    .observe (.require (.lt (.reg 1) (.reg 2)))⟩ := by decide
example : Check.site ⟨1, [.eq (.reg 3) (.reg 4)], .observe (.require (.eq (.reg 4) (.reg 3)))⟩ := by decide
example : ¬ Check.site ⟨1, [.le (.reg 3) (.reg 4)], .observe (.require (.eq (.reg 4) (.reg 3)))⟩ := by decide
example : Check.site ⟨1, [.lt (.num 0) (.reg 1)], .observe (.require (.ne (.reg 1) (.num 0)))⟩ := by decide
example : ¬ Check.site ⟨1, [.le (.num 0) (.reg 1)], .observe (.require (.ne (.reg 1) (.num 0)))⟩ := by decide
example : Check.site ⟨1, [], .observe (.require (.le (.num 2) (.num 3)))⟩ := by decide
