import GoVerify

namespace GV.Concrete

-- Only a successful observation carries evidence. A failed guard is
-- interpreted by the caller in context (body, precondition or annotation).
inductive Fault where
  | guard
  | rejected
  | unsupported
  | fuel
  | growth (layout need : Nat)
  deriving Repr

structure Value (e : Expr α) where
  val : α
  ok : safe e
  agrees : eval e = val

-- Visit every element even for exists. A true witness does not excuse an
-- undefined body elsewhere in the domain.
private def sweep (all : Bool) (body : Nat → Expr Bool)
    (visit : ∀ i, Except Fault (Value (body i))) :
    (n : Nat) → Except Fault (Value (.bounded all n body))
  | 0 => .ok ⟨all, by simp [safe], by cases all <;> simp [eval]⟩
  | n+1 => do
    let a ← sweep all body visit n
    let b ← visit n
    let result := if all then a.val && b.val else a.val || b.val
    have hSafe : safe (.bounded all (n + 1) body) := by
      simpa only [safe, Nat.forall_lt_succ_right] using And.intro a.ok b.ok
    have hAgrees : eval (.bounded all (n + 1) body) = result := by
      rw [Bool.eq_iff_iff]
      cases all <;> simp [eval, result, Nat.forall_lt_succ_right, Nat.exists_lt_succ_right,
        ← a.agrees, ← b.agrees]
    return ⟨result, hSafe, hAgrees⟩

def compute : (e : Expr α) → Except Fault (Value e)
  | .growth layout need choice =>
    if choice < need then .error (.growth layout need)
    else .ok ⟨(), by simp [safe], by simp [eval]⟩
  | .pure x => .ok ⟨x, by simp [safe], by simp [eval]⟩
  | @Expr.guard _ p d x =>
    if h : p then .ok ⟨x, by simpa [safe] using h, by simp [eval]⟩ else .error .guard
  | .bind e k => do
    let a ← compute e
    let b ← compute (k a.val)
    return ⟨b.val, by simp [safe, a.ok, a.agrees, b.ok], by simp [eval, a.agrees, b.agrees]⟩
  | .branch true y _ => do
    let a ← compute y
    return ⟨a.val, by simp [safe, a.ok], by simp [eval, a.agrees]⟩
  | .branch false _ n => do
    let a ← compute n
    return ⟨a.val, by simp [safe, a.ok], by simp [eval, a.agrees]⟩
  | .bounded all n f => sweep all f (fun i => compute (f i)) n
  | .quant .. | .test .. => .error .unsupported

-- Verification interprets direct calls using arbitrary oracles. A concrete
-- test instead links the selected helper bodies before running the machine.
-- Bind the caller continuation on normal and early exits from the callee.
private def mapLoopResult (f : α → β) : LoopResult σ α → LoopResult σ β
  | .step s => .step s
  | .stop s => .stop s
  | .returned a => .returned (f a)

private def mapReturn (f : α → β) : Cmd α → Cmd β
  | .reject => .reject
  | .ret e => .ret (lift1 f e)
  | .bind e k => .bind e (fun x => mapReturn f (k x))
  | .branch e y n => .branch e (mapReturn f y) (mapReturn f n)
  | .call id s e k => .call id s e (fun x => mapReturn f (k x))
  | .loop j x t i m b exit => .loop j x t i m
      (fun z s => mapReturn (mapLoopResult f) (b z s))
      (fun s => mapReturn f (exit s))

private def chain (next : α → Cmd β) : Cmd α → Cmd β
  | .reject => .reject
  | .ret e => .bind e next
  | .bind e k => .bind e (fun x => chain next (k x))
  | .branch e y n => .branch e (chain next y) (chain next n)
  | .call id s e k => .call id s e (fun x => chain next (k x))
  | .loop j x t i m b exit => .loop j x t i m
      (fun z s => chain (fun r => match r with
        | .step u => .ret (.pure (.step u))
        | .stop u => .ret (.pure (.stop u))
        | .returned a => mapReturn LoopResult.returned (next a)) (b z s))
      (fun s => chain next (exit s))

def link (args : Expr A) (body : A → Cmd B) (next : B → Cmd α) : Cmd α :=
  .bind args (fun a => chain next (body a))

-- A trace can refute annotations while still yielding a normal result.
-- Annotations never choose the next control step.
structure Issue where
  kind : String
  iteration : Nat
  deriving Repr

structure Execution (c : Cmd α) where
  result : α
  issue : Option Issue
  remaining : Nat
  sound : ∀ (o : Calls) (k : Stack α),
    Finishes o (.ret (.pure result)) k → Finishes o c k

def observe (n : Nat) (inv : Expr Bool) (measure : Expr Int) (prev : Option Int) :
    Option Issue × Option Int :=
  let check : Option Issue := match compute inv with
    | .error .unsupported => some ⟨"unsupported",n⟩
    | .error _ => some ⟨"unsafe-invariant",n⟩
    | .ok r => if r.val then none else some ⟨"invariant",n⟩
  match compute measure with
  | .error _ => (check.orElse fun _ => some ⟨"unsafe-measure",n⟩, none)
  | .ok m =>
    let bad := m.val < 0 || prev.any (fun x => x ≤ m.val)
    (check.orElse fun _ => if bad then some ⟨"decreases",n⟩ else none, some m.val)

def run (fuel : Nat) (prev : Option Int) (c : Cmd α) : Except Fault (Execution c) :=
  match fuel with
  | 0 => .error .fuel
  | fuel+1 => match c with
    | .reject => .error .rejected
    | .ret e => do
      let v ← compute e
      return ⟨v.val, none, fuel, by
        intro o k hReturn
        cases hReturn with
        | done _ hPost => exact .done v.ok (by simpa only [v.agrees] using hPost)
        | pop _ hRest => exact .pop v.ok (by simpa only [v.agrees] using hRest)⟩
    | .bind e k => do
      let v ← compute e
      let r ← run fuel none (k v.val)
      return ⟨r.result, r.issue, r.remaining, by
        intro o s hReturn
        have hRest : Finishes o (k (eval e)) s := by
          simpa only [v.agrees] using r.sound o s hReturn
        exact .bind v.ok hRest⟩
    | .branch e y n => do
      let v ← compute e
      if hGuard : v.val = true then
        let r ← run fuel none y
        return ⟨r.result, r.issue, r.remaining, fun o s hReturn =>
          .yes ⟨v.ok, v.agrees.trans hGuard⟩ (r.sound o s hReturn)⟩
      else
        let r ← run fuel none n
        return ⟨r.result, r.issue, r.remaining, fun o s hReturn =>
          .no v.ok (v.agrees.trans (by simpa using hGuard)) (r.sound o s hReturn)⟩
    | .call .. => .error .unsupported
    | .loop j x t inv m b exit => do
      let v ← compute (t j x)
      let (issue,last) := observe j (inv j x) (m j x) prev
      if hGuard : v.val = true then
        let step ← run fuel none (b j x)
        let prior := match step.result with
          | .step _ => last
          | _ => none
        let r ← run (min fuel step.remaining) prior (resume j t inv m b exit step.result)
        return ⟨r.result, issue <|> step.issue <|> r.issue, r.remaining, by
          intro o s hReturn
          let resumeLoop := resume j t inv m b exit
          have hRest : Finishes o (resumeLoop step.result) s := r.sound o s hReturn
          have hBody : Finishes o (b j x) (.push resumeLoop s) :=
            step.sound o _ (.pop (by simp [safe]) hRest)
          exact .enter ⟨v.ok, v.agrees.trans hGuard⟩ hBody⟩
      else
        let r ← run fuel none (exit x)
        return ⟨r.result, issue <|> r.issue, r.remaining, fun o s hReturn =>
          .leave v.ok (v.agrees.trans (by simpa using hGuard)) (r.sound o s hReturn)⟩
termination_by fuel
decreasing_by all_goals omega

theorem finishes (r : Execution c) (o : Calls) :
    Finishes o c (.halt (fun a => a = r.result)) :=
  r.sound o _ (.done (by simp [safe]) rfl)

end GV.Concrete
