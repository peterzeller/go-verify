/-!
A prototype of mutable local variables for `contract-language.md`. It is not
part of the verifier and leaves out the heap, calls and the safety of
expressions.

Each Go variable has a number. The translator emits one command per Go
statement and never says which variables a statement changes: `assigned`
computes that here, and `sound` covers it.
-/
namespace GV.Proposal.Locals

abbrev Env (T : Nat → Type) := (i : Nat) → T i

def Env.set (s : Env T) (i : Nat) (v : T i) : Env T :=
  fun j => if h : i = j then h ▸ v else s j

inductive Stmt (T : Nat → Type) (R : Type) where
  | skip
  | assign (i : Nat) (e : Env T → T i)
  | seq (a b : Stmt T R)
  | branch (c : Env T → Bool) (yes no : Stmt T R)
  | loop (c : Env T → Bool) (inv : Env T → Prop) (measure : Env T → Int) (body : Stmt T R)
  | brk
  | cont
  | ret (e : Env T → R)

-- How a statement ends. Only `next` continues with the following one.
inductive End (R : Type) where
  | next | brk | cont | ret (r : R)

inductive Runs : Stmt T R → Env T → End R → Env T → Prop where
  | skip : Runs .skip s .next s
  | assign : Runs (.assign i e) s .next (s.set i (e s))
  | seq : Runs a s .next t → Runs b t o u → Runs (.seq a b) s o u
  | stop : Runs a s o t → o ≠ .next → Runs (.seq a b) s o t
  | yes : c s = true → Runs a s o t → Runs (.branch c a b) s o t
  | no : c s = false → Runs b s o t → Runs (.branch c a b) s o t
  | again : c s = true → Runs body s e t → e = .next ∨ e = .cont →
      Runs (.loop c inv m body) t o u → Runs (.loop c inv m body) s o u
  | leave : c s = true → Runs body s .brk t → Runs (.loop c inv m body) s .next t
  | returned : c s = true → Runs body s (.ret r) t → Runs (.loop c inv m body) s (.ret r) t
  | exit : c s = false → Runs (.loop c inv m body) s .next s
  | brk : Runs .brk s .brk s
  | cont : Runs .cont s .cont s
  | ret : Runs (.ret e) s (.ret (e s)) s

/-! ## Which variables change -/

def Stmt.assigned : Stmt T R → List Nat
  | .assign i _ => [i]
  | .seq a b | .branch _ a b => a.assigned ++ b.assigned
  | .loop _ _ _ body => body.assigned
  | _ => []

def Same (is : List Nat) (s t : Env T) := ∀ j, j ∉ is → t j = s j

theorem unassigned {c : Stmt T R} (h : Runs c s o t) : Same c.assigned s t := by
  induction h with
  | assign =>
    intro j hj
    simp only [Stmt.assigned, List.mem_singleton] at hj
    simp [Env.set, Ne.symm hj]
  | seq _ _ iha ihb =>
    intro j hj
    simp only [Stmt.assigned, List.mem_append, not_or] at hj
    rw [ihb j hj.2, iha j hj.1]
  | stop _ _ ih | yes _ _ ih =>
    intro j hj
    exact ih j (fun h => hj (List.mem_append_left _ h))
  | no _ _ ih =>
    intro j hj
    exact ih j (fun h => hj (List.mem_append_right _ h))
  | again _ _ _ _ iha ihb =>
    intro j hj
    rw [ihb j hj, iha j hj]
  | leave _ _ ih | returned _ _ ih => exact ih
  | _ => intro j _; rfl

/-! ## Verification conditions -/

def vc : Stmt T R → (End R → Env T → Prop) → Env T → Prop
  | .skip, Q, s => Q .next s
  | .assign i e, Q, s => Q .next (s.set i (e s))
  | .seq a b, Q, s => vc a (fun o t => match o with | .next => vc b Q t | o => Q o t) s
  | .branch c a b, Q, s => (c s = true → vc a Q s) ∧ (c s = false → vc b Q s)
  | .brk, Q, s => Q .brk s
  | .cont, Q, s => Q .cont s
  | .ret e, Q, s => Q (.ret (e s)) s
  -- The body may change only what it assigns. Other facts survive the loop.
  | .loop c inv m body, Q, s => inv s ∧ ∀ t, Same body.assigned s t → inv t →
      (c t = false → Q .next t) ∧
      (c t = true → 0 ≤ m t ∧ vc body (fun o u => match o with
        | .next | .cont => inv u ∧ m u < m t
        | .brk => Q .next u
        | .ret r => Q (.ret r) u) t)

theorem sound (c : Stmt T R) : ∀ Q s, vc c Q s → ∃ o t, Runs c s o t ∧ Q o t := by
  induction c with
  | skip => exact fun _ _ h => ⟨_, _, .skip, h⟩
  | assign => exact fun _ _ h => ⟨_, _, .assign, h⟩
  | brk => exact fun _ _ h => ⟨_, _, .brk, h⟩
  | cont => exact fun _ _ h => ⟨_, _, .cont, h⟩
  | ret => exact fun _ _ h => ⟨_, _, .ret, h⟩
  | seq a b iha ihb =>
    intro Q s h
    obtain ⟨o, t, ha, hQ⟩ := iha _ _ h
    cases o with
    | next =>
      obtain ⟨o, u, hb, hQ⟩ := ihb _ _ hQ
      exact ⟨o, u, .seq ha hb, hQ⟩
    | _ => exact ⟨_, t, .stop ha (by simp), hQ⟩
  | branch c a b iha ihb =>
    intro Q s h
    cases hc : c s with
    | true =>
      obtain ⟨o, t, hr, hQ⟩ := iha _ _ (h.1 hc)
      exact ⟨o, t, .yes hc hr, hQ⟩
    | false =>
      obtain ⟨o, t, hr, hQ⟩ := ihb _ _ (h.2 hc)
      exact ⟨o, t, .no hc hr, hQ⟩
  | loop c inv m body ih =>
    intro Q s ⟨hinv, h⟩
    suffices H : ∀ n : Nat, ∀ t, m t < n → Same body.assigned s t → inv t →
        ∃ o u, Runs (.loop c inv m body) t o u ∧ Q o u from
      H ((m s).toNat + 1) s (by omega) (fun _ _ => rfl) hinv
    intro n
    induction n with
    | zero =>
      intro t hn hsame ht
      cases hc : c t with
      | false => exact ⟨_, t, .exit hc, (h t hsame ht).1 hc⟩
      | true => have := ((h t hsame ht).2 hc).1; omega
    | succ n ihn =>
      intro t hn hsame ht
      cases hc : c t with
      | false => exact ⟨_, t, .exit hc, (h t hsame ht).1 hc⟩
      | true =>
        obtain ⟨hm, hb⟩ := (h t hsame ht).2 hc
        obtain ⟨o, u, hr, hQ⟩ := ih _ _ hb
        have hu : Same body.assigned s u := fun j hj => by rw [unassigned hr j hj, hsame j hj]
        cases o with
        | next | cont =>
          obtain ⟨o, v, hl, hQ'⟩ := ihn u (by have := hQ.2; omega) hu hQ.1
          exact ⟨o, v, .again hc hr (by simp) hl, hQ'⟩
        | brk => exact ⟨_, u, .leave hc hr, hQ⟩
        | ret r => exact ⟨_, u, .returned hc hr, hQ⟩

/-! ## Examples -/

section
-- Variable 0 is `b`, 1 is `n`, 2 is `i`.
abbrev Types : Nat → Type
  | 0 => Bool
  | _ => Int

-- n := 1; if b { n = 2 }; return n
def pick : Stmt Types Int :=
  .seq (.assign 1 fun _ => (1 : Int))
    (.seq (.branch (fun s => s 0) (.assign 1 fun _ => (2 : Int)) .skip) (.ret fun s => s 1))

example (s : Env Types) :
    vc pick (fun o _ => o = .ret (if s 0 then 2 else 1)) s := by
  simp +contextual [pick, vc, Env.set]

-- Always returning 1 would need `b` to be false.
example (s : Env Types) (h : vc pick (fun o _ => o = .ret 1) s) : s 0 = false := by
  simpa [pick, vc, Env.set] using h

-- n := 7; for i := 0; i < 3; i++ {}; return n
-- The invariant doesn't mention `n`: the loop doesn't assign it.
def keep : Stmt Types Int :=
  .seq (.assign 1 fun _ => (7 : Int)) (.seq (.assign 2 fun _ => (0 : Int))
    (.seq (.loop (fun s => decide ((s 2 : Int) < 3)) (fun s => (s 2 : Int) ≤ 3) (fun s => (3 - s 2 : Int))
      (.assign 2 fun s => (s 2 + 1 : Int))) (.ret fun s => s 1)))

example (s : Env Types) : vc keep (fun o _ => o = .ret 7) s := by
  refine ⟨by simp [Env.set], fun t same inv => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · have : t 1 = (7 : Int) := by simp [same 1 (by simp [Stmt.assigned]), Env.set]
    simp [vc, this]
  · have step : ∀ a : Int, a < 3 → 0 ≤ 3 - a ∧ a + 1 ≤ 3 ∧ 3 - (a + 1) < 3 - a := by omega
    exact step (t 2) (of_decide_eq_true h)
end

end GV.Proposal.Locals
