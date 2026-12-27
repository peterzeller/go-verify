import Memory

open GV.Mem

namespace GV.Concrete

-- Only a successful observation carries evidence. A failed guard is
-- interpreted by the caller in context (body, precondition or annotation).
inductive Fault where
  | guard
  | rejected
  | assertion (id : Nat)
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

-- A trace can refute annotations while still yielding a normal result.
-- Annotations never choose the next control step.
structure Issue where
  kind : String
  iteration : Nat
  deriving Repr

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

structure Execution (w : World) (s : σ) (c : Cmd σ R) where
  final : World
  vars : σ
  ending : End R
  issue : Option Issue
  remaining : Nat
  sound : ∀ o : Calls, Runs o c w s ending final vars

-- Run a command. The result carries a proof that the semantics of the
-- proofs allows exactly this run. Calls run the body that `inline` supplies;
-- a call without a body has no concrete meaning. `turn` and `prev` count
-- iterations and hold the last measure of the loop that is running.
def run (fuel turn : Nat) (prev : Option Int) (w : World) (s : σ) (c : Cmd σ R) :
    Except Fault (Execution w s c) :=
  match fuel with
  | 0 => .error .fuel
  | fuel+1 => match c with
    | .reject => .error .rejected
    | .skip => .ok ⟨w, s, .next, none, fuel, fun _ => .skip⟩
    | .brk => .ok ⟨w, s, .brk, none, fuel, fun _ => .brk⟩
    | .check id e none => match compute (e w s) with
      | .error .guard => .error (.assertion id)
      | .error fault => .error fault
      | .ok v =>
        if h : v.val = true then
          .ok ⟨w, s, .next, none, fuel, fun _ => .check ⟨v.ok, v.agrees.trans h⟩ nofun⟩
        else .error (.assertion id)
    -- Shares are obligations of the original program.
    | .check _ _ (some _) => .error .unsupported
    | .cont => .ok ⟨w, s, .cont, none, fuel, fun _ => .cont⟩
    | .ret e => do
      let v ← compute (e w s)
      return ⟨w, s, .ret v.val, none, fuel, fun _ => v.agrees ▸ .ret v.ok⟩
    | .assign e => do
      let v ← compute (e w s)
      return ⟨w, v.val, .next, none, fuel, fun _ => v.agrees ▸ .assign v.ok⟩
    | .seq a b => do
      let first ← run fuel 0 none w s a
      match h : first.ending with
      | .next =>
        let r ← run (min fuel first.remaining) 0 none first.final first.vars b
        return ⟨r.final, r.vars, r.ending, first.issue <|> r.issue, r.remaining, fun o =>
          .seq (h ▸ first.sound o) (r.sound o)⟩
      | .brk | .cont | .ret _ =>
        return ⟨first.final, first.vars, first.ending, first.issue, first.remaining, fun o =>
          .stop (first.sound o) (by simp [h])⟩
    | .bind e k => do
      let v ← compute (e w s)
      let r ← run fuel 0 none w s (k v.val)
      return ⟨r.final, r.vars, r.ending, r.issue, r.remaining, fun o =>
        .bind v.ok (by simpa only [v.agrees] using r.sound o)⟩
    | .branch e a b => do
      let v ← compute (e w s)
      if h : v.val = true then
        let r ← run fuel 0 none w s a
        return ⟨r.final, r.vars, r.ending, r.issue, r.remaining, fun o =>
          .yes ⟨v.ok, v.agrees.trans h⟩ (r.sound o)⟩
      else
        let r ← run fuel 0 none w s b
        return ⟨r.final, r.vars, r.ending, r.issue, r.remaining, fun o =>
          .no v.ok (v.agrees.trans (by simpa using h)) (r.sound o)⟩
    | .store l v => do
      let loc ← compute (l w s)
      let val ← compute (v w s)
      if h : w.full loc.val then
        return ⟨w.write loc.val val.val, s, .next, none, fuel, fun o => by
          have run : @Runs o σ R (.store l v) w s _ _ _ :=
            .store loc.ok val.ok (loc.agrees.symm ▸ h)
          simpa only [loc.agrees, val.agrees] using run⟩
      else throw .guard
    | .alloc init k => do
      let r ← run fuel 0 none (w.alloc (init w s)) s (k w.next)
      return ⟨r.final, r.vars, r.ending, r.issue, r.remaining, fun o => .alloc (r.sound o)⟩
    | .call .. => .error .unsupported
    | .inline args vars body k => do
      let a ← compute (args w s)
      let callee ← run fuel 0 none w (vars a.val) (body w a.val)
      match h : callee.ending with
      | .ret x =>
        let r ← run (min fuel callee.remaining) 0 none callee.final s (k x)
        return ⟨r.final, r.vars, r.ending, callee.issue <|> r.issue, r.remaining, fun o =>
          .inline a.ok (by simpa only [a.agrees, h] using callee.sound o) (r.sound o)⟩
      | _ => throw .rejected
    | .loop test inv holds measure body post => do
      let v ← compute (test w s)
      let (issue, last) := observe turn (inv w s) (measure w s) prev
      if h : v.val = true then
        let step ← run fuel 0 none w s body
        let again (hr : step.ending = .next ∨ step.ending = .cont) :
            Except Fault (Execution w s (.loop test inv holds measure body post)) := do
          let after ← run (min fuel step.remaining) 0 none step.final step.vars post
          match hp : after.ending with
          | .next =>
            let r ← run (min fuel after.remaining) (turn + 1) last after.final after.vars
              (.loop test inv holds measure body post)
            return ⟨r.final, r.vars, r.ending, issue <|> step.issue <|> after.issue <|> r.issue,
              r.remaining, fun o => .again ⟨v.ok, v.agrees.trans h⟩ (step.sound o) hr
                (hp ▸ after.sound o) (r.sound o)⟩
          | _ => throw .rejected
        match hs : step.ending with
        | .next => again (.inl hs)
        | .cont => again (.inr hs)
        | .brk =>
          return ⟨step.final, step.vars, .next, issue <|> step.issue, step.remaining, fun o =>
            .leave ⟨v.ok, v.agrees.trans h⟩ (hs ▸ step.sound o)⟩
        | .ret x =>
          return ⟨step.final, step.vars, .ret x, issue <|> step.issue, step.remaining, fun o =>
            .returned ⟨v.ok, v.agrees.trans h⟩ (hs ▸ step.sound o)⟩
      else
        return ⟨w, s, .next, issue, fuel, fun _ =>
          .exit v.ok (v.agrees.trans (by simpa using h))⟩
termination_by fuel
decreasing_by all_goals omega

theorem runs {w : World} {s : σ} {c : Cmd σ R} (r : Execution w s c) (o : Calls) :
    Runs o c w s r.ending r.final r.vars := r.sound o

open Lean in
run_cmd do
  for name in [``GV.Concrete.run, ``GV.Concrete.runs] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "disallowed proof dependency {ax}"
