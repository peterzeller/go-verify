import GoVerify

/-!
Project checking forgets data irrelevant to safety. An observation can select
any local operation or follow any child activation (a call, a nested loop, or
a back edge). It need not predict which operation failed or which call
diverged. Every choice is quantified in the input of the same GV.Program.

Cutting at calls and loop iterations leaves finite straight-line fragments.
Consequently a finite fault has an observation path to the fault and a
diverging execution has an infinite path of child activations. Dropping
control dependencies gives *more* choices to the environment.
-/

namespace GV.Runtime

-- Registers are observations of values at a site. Arithmetic not needed by
-- an observation can be forgotten entirely. In particular we never assume
-- machine addition agrees with mathematical addition.
inductive Atom where
  | num (z : Int)
  | reg (i : Nat)
  deriving DecidableEq, Repr

abbrev Env := Nat → Int

def Atom.read (ρ : Env) : Atom → Int
  | .num z => z
  | .reg i => ρ i

-- A slot joins values from different observations. For example, each caller
-- publishes an argument, and the callee can receive *any* published value.
-- A zero flag records nil, a failed refinement or an exceptional outcome.
abbrev History := Nat → Prop

-- The value at a reverse loop header, including the final failed test.
-- Arithmetic is signed Go subtraction even at zero.
inductive Countdown (size : Int) : Int → Prop where
  | start : Countdown size (Int.bmod (size - 1) (2 ^ 64))
  | next {i} : Countdown size i → 0 ≤ i → Countdown size (Int.bmod (i - 1) (2 ^ 64))

theorem Countdown.lt_bound {size i : Int} (values : Countdown size i)
    (lo : 0 ≤ size) (hi : size < 9223372036854775808) : i < size := by
  induction values with
  | start =>
    have hStart : Int.bmod (size - 1) (2 ^ 64) = size - 1 :=
      Int.bmod_eq_self_of_le (by omega) (by omega)
    omega
  | @next j _ hNonneg hPrevious =>
    have hStep : Int.bmod (j - 1) (2 ^ 64) = j - 1 :=
      Int.bmod_eq_self_of_le (by omega) (by omega)
    omega

inductive Fact where
  | le (a b : Atom)
  | lt (a b : Atom)
  | eq (a b : Atom)
  | ne (a b : Atom)
  | fromSlot (key : Nat) (value : Atom)
  | depthBelow (bound : Nat)
  | lastIndex (i size : Atom)
  | countdown (i size : Atom)
  deriving DecidableEq, Repr

def Fact.holds (seen : History) (depth : Nat) (ρ : Env) : Fact → Prop
  | .le a b => a.read ρ ≤ b.read ρ
  | .lt a b => a.read ρ < b.read ρ
  | .eq a b => a.read ρ = b.read ρ
  | .ne a b => a.read ρ ≠ b.read ρ
  | .fromSlot k a => a.read ρ ≠ 0 ∨ seen k
  | .depthBelow n => depth < n
  | .lastIndex i n => 0 ≤ n.read ρ ∧ n.read ρ < 9223372036854775808 ∧
      i.read ρ = Int.bmod (n.read ρ - 1) (2 ^ 64)
  | .countdown i n => 0 ≤ n.read ρ ∧ n.read ρ < 9223372036854775808 ∧
      Countdown (n.read ρ) (i.read ρ)

-- The 64-bit Go allocator rejects a request beyond 2^48 bytes. During
-- growth reserve space for doubling and allocator rounding. An element
-- with no storage can still overflow the signed Go length.
def maxLen : Int := 9223372036854775807
def maxBytes : Int := 281474976710656
def growthBytes : Int := 140737488338944

def capacityLimit (budget : Int) (stride : Nat) : Int :=
  if stride = 0 then maxLen else budget / stride

theorem allocation_bound {budget count : Int} {stride : Nat}
    (hBudget : 0 ≤ budget) (hSmall : budget ≤ maxLen)
    (hCount : count ≤ capacityLimit budget stride) :
    count ≤ maxLen ∧ count * stride ≤ budget := by
  by_cases hZero : stride = 0
  · have hLen : count ≤ maxLen := by simpa [capacityLimit, hZero] using hCount
    have hBytes : count * stride ≤ budget := by simpa [hZero] using hBudget
    exact ⟨hLen, hBytes⟩
  have hStride : 0 < (stride : Int) := by omega
  have hFit : count ≤ budget / stride := by simpa [capacityLimit, hZero] using hCount
  have hBytes : count * stride ≤ budget := (Int.le_ediv_iff_mul_le hStride).mp hFit
  have hLen : count ≤ maxLen := calc
    count ≤ budget / stride := hFit
    _ ≤ budget := Int.ediv_le_self _ hBudget
    _ ≤ maxLen := hSmall
  exact ⟨hLen, hBytes⟩

-- A comparison an unchecked library specification requires of its caller.
inductive Bound where
  | le (a b : Atom)
  | lt (a b : Atom)
  | eq (a b : Atom)
  | ne (a b : Atom)
  deriving Repr

def Bound.holds (ρ : Env) : Bound → Prop
  | .le a b => a.read ρ ≤ b.read ρ
  | .lt a b => a.read ρ < b.read ρ
  | .eq a b => a.read ρ = b.read ρ
  | .ne a b => a.read ρ ≠ b.read ρ

-- Op describes the observed primitive, not a proof hint. In particular,
-- even discarded operands and failures followed by recover have guards.
inductive Op where
  | deref (ptr : Atom)
  | invoke (fn : Atom)
  | mapStore (dict : Atom)
  | comparable (key : Atom)
  | assertion (ok : Atom)
  | index (i size : Atom)
  | slice (lo hi capacity : Atom)
  | make (size capacity : Atom) (stride : Nat)
  | extend (base extra : Atom) (stride : Nat)
  | divide (denom : Atom)
  | shift (amount : Atom)
  | canIncrement (cursor : Atom)
  | require (bound : Bound)
  | panic
  deriving Repr

def Op.defined (ρ : Env) : Op → Prop
  | .deref x | .invoke x | .mapStore x | .comparable x | .assertion x
  | .divide x => x.read ρ ≠ 0
  | .index i size => 0 ≤ i.read ρ ∧ i.read ρ < size.read ρ
  | .slice lo hi cap => 0 ≤ lo.read ρ ∧ lo.read ρ ≤ hi.read ρ ∧ hi.read ρ ≤ cap.read ρ
  | .make size cap stride => 0 ≤ size.read ρ ∧ size.read ρ ≤ cap.read ρ ∧
      cap.read ρ ≤ maxLen ∧ cap.read ρ * stride ≤ maxBytes
  | .extend x y stride => 0 ≤ x.read ρ ∧ 0 ≤ y.read ρ ∧
      x.read ρ + y.read ρ ≤ maxLen ∧
      2 * ((x.read ρ + y.read ρ) * stride) + 32768 ≤ maxBytes
  | .shift n => 0 ≤ n.read ρ
  | .canIncrement i => i.read ρ < 9223372036854775807
  | .require b => b.holds ρ
  | .panic => False

inductive Iteration where
  | finite -- a Go range with a finite source
  | external (id : Nat) -- a progress contract on a library iterator
  | increment (bound : Atom)
  | decrease (before after : Atom)
  | decrement
  | halve
  | unchecked
  deriving Repr

inductive Action where
  | observe (op : Op)
  | publish (key : Nat) (value : Atom)
  | foreign (id : Nat)
  | call (target : Nat)
  | nest (target : Nat)
  | again (kind : Iteration)
  deriving Repr

structure Site where
  node : Nat
  guards : List Fact
  act : Action
  deriving Repr

abbrev Code := List Site

structure Frame where
  node : Nat
  depth : Nat
  remaining : Word

structure Choice where
  site : Site
  values : Env
  initial : Word

def Enabled (code : Code) (seen : History) (s : Frame) (c : Choice) :=
  c.site ∈ code ∧ c.site.node = s.node ∧
  ∀ g ∈ c.site.guards, g.holds seen s.depth c.values

-- Histories start empty. A bad value may be observed at a read only after
-- a corresponding publication. We abstract away ordering between other
-- writes and every subsequent choice of alias.
inductive Reachable (code : Code) : History → Prop where
  | initial : Reachable code (fun _ => False)
  | send {h s c key value} : Reachable code h → Enabled code h s c →
      c.site.act = .publish key value →
      Reachable code (fun k => h k ∨ (k = key ∧ value.read c.values = 0))

def Action.library : Action → Option Nat
  | .foreign id | .again (.external id) => some id
  | _ => none

-- Each imported operation has a unit response for the safety projection.
-- Result observations are nondeterministic subject to its free contract.
def free : Contract Env Unit where
  borrow := fun _ _ => True
  pre := fun _ _ => .pure true
  post := fun _ _ _ => .pure true

def imports (code : Code) (w : World) (o : Calls) :=
  ∀ site ∈ code, ∀ id, site.act.library = some id → Meets w o id free

-- Within one loop, remaining is the number of items left for a finite
-- iterator, or the order-preserving encoding of a signed Go loop variable.
-- A rising counter is stored in reversed signed order.
def rising (n : Word) : Word := BitVec.ofInt 64 (9223372036854775807 - (n.toNat : Int))
def falling (n : Word) : Word := n - (9223372036854775808 : Word)

def Iteration.active (ρ : Env) (r : Word) : Iteration → Prop
  | .finite | .external .. => r.toNat > 0
  | .increment bound => (rising r).toInt < bound.read ρ
  | .decrease before _ => before.read ρ = r.toNat
  | .decrement => (falling r).toInt ≥ 0
  | .halve => (falling r).toInt > 0
  | .unchecked => True

def Iteration.advance (ρ : Env) (r : Word) : Iteration → Word
  | .finite | .external .. => r - 1
  | .increment _ => BitVec.ofInt 64 (9223372036854775807 - (rising r + 1).toInt)
  | .decrease _ after => BitVec.ofNat 64 (after.read ρ).toNat
  | .decrement => falling (falling r - 1)
  | .halve => falling (BitVec.ofInt 64 ((falling r).toInt / 2))
  | .unchecked => r

def running (code : Code) (seen : History) (s : Frame) (c : Choice) :=
  Enabled code seen s c ∧
    match c.site.act with
    | .again it => it.active c.values s.remaining
    | _ => True

-- Count only edges that consume a depth check. In particular a generated
-- method wrapper can be absent from runtime.Callers. Every cycle contains
-- an edge that cannot descend by node number alone.
def childDepth (s : Frame) (dst : Nat) : Nat :=
  if dst < s.node then s.depth else s.depth + 1

def proceed (s : Frame) (c : Choice) : LoopResult Frame Unit :=
  match c.site.act with
  | .call dst => .step ⟨dst, childDepth s dst, c.initial⟩
  | .nest dst => .step ⟨dst, s.depth, c.initial⟩
  | .again it => .step {s with remaining := it.advance c.values s.remaining}
  | _ => .stop s

open scoped Classical in
noncomputable def action (s : Frame) (c : Choice) : Cmd (LoopResult Frame Unit) :=
  match c.site.act.library with
  | some id => .call id free (.pure c.values) (fun _ => .ret (.pure (proceed s c)))
  | none =>
    match c.site.act with
    | .observe op => .ret (.guard (op.defined c.values) (.stop s))
    | _ => .ret (.pure (proceed s c))

-- A call descending in the acyclic part needs no depth check. A checked
-- depth limit can break recursive cycles. Neither rank affects execution.
def depthLimit : Nat := 9223372036854775807
def radix : Nat := 18446744073709551616

def rank (s : Frame) : Nat :=
  ((depthLimit - s.depth) * radix + s.node) * radix + s.remaining.toNat

structure Input where
  seen : History
  start : Frame
  choose : Nat → Choice

noncomputable def program (code : Code) : Program Input Unit where
  spec := { borrow := fun w _ => w.own = w.ledger.capacity
            pre := fun _ input => .test (Reachable code input.seen)
            post := fun _ _ _ => .pure true }
  body := fun _ input =>
    .loop 0 input.start
      (fun i s => .test (running code input.seen s (input.choose i)))
      (fun _ _ => .pure true)
      (fun _ s => .pure (rank s : Int))
      (fun i s => action s (input.choose i))
      (fun _ => .ret (.pure ()))
  deps := imports code

end GV.Runtime

namespace GV.Runtime

private theorem rising_read (r : Word) :
    (rising r).toInt = 9223372036854775807 - (r.toNat : Int) := by
  have hFits := r.isLt
  rw [rising, BitVec.toInt_ofInt, Int.bmod_eq_self_of_le (by omega) (by omega)]

private theorem falling_read (r : Word) :
    (falling r).toInt = (r.toNat : Int) - wordLimit := by
  have hFits := r.isLt
  simp [falling, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

private theorem decrement_progress {r : Word} (h : 0 < r.toNat) :
    (r - 1).toNat < r.toNat := by
  have hFits := r.isLt
  simp [BitVec.toNat_sub]
  omega

private theorem increment_progress {r : Word} (h : (rising r).toInt < 9223372036854775807) :
    (BitVec.ofInt 64 (9223372036854775807 - (rising r + 1).toInt)).toNat < r.toNat := by
  have hFits := r.isLt
  have hRead := rising_read r
  have hStep := signed_inc h
  rw [BitVec.toNat_ofInt, hStep, hRead]
  omega

private theorem countdown_progress {r : Word} (h : 0 ≤ (falling r).toInt) :
    (falling (falling r - 1)).toNat < r.toNat := by
  have hFits := r.isLt
  have hRead := falling_read r
  simp [falling, BitVec.toNat_sub]
  omega

private theorem halve_progress {r : Word} (h : 0 < (falling r).toInt) :
    (falling (BitVec.ofInt 64 ((falling r).toInt / 2))).toNat < r.toNat := by
  have hFits := r.isLt
  have hRead := falling_read r
  simp only [falling_read]
  simp [falling, BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

end GV.Runtime

namespace GV.Runtime
namespace Check

abbrev Clean (h : History) := ∀ k, ¬h k

structure Context (gs : List Fact) (ρ : Env) (depth : Nat) (h : History) : Prop where
  clean : Clean h
  facts : ∀ g ∈ gs, g.holds h depth ρ

-- The certificate checker only needs a small fragment of arithmetic.
-- Implication rules here are about comparisons, never about recognizing
-- names of variables, functions or positions in the source.
def directLt (gs : List Fact) (x y : Atom) : Bool :=
  match x, y with
  | .num a, .num b => decide (a < b)
  | _, _ => decide (Fact.lt x y ∈ gs)

def directLe (gs : List Fact) (x y : Atom) : Bool :=
  decide (x = y) || directLt gs x y || decide (Fact.le x y ∈ gs) ||
    decide (Fact.eq x y ∈ gs) || decide (Fact.eq y x ∈ gs)

def transfers (x : Atom) : Fact → Bool
  | .fromSlot _ v => decide (v = x)
  | _ => false

def nonzero (gs : List Fact) (x : Atom) : Bool :=
  directLt gs (.num 0) x || directLt gs x (.num 0) ||
    decide (Fact.ne x (.num 0) ∈ gs) || decide (Fact.ne (.num 0) x ∈ gs) ||
    gs.any (transfers x)

-- Transferring a bound through one known comparison is enough for common
-- guards such as len(xs) == 1, i < len(xs) ≤ cap(xs), and nonempty slices.
def through (gs : List Fact) (x y a b : Atom) : Bool :=
  (decide (x = a) && directLt gs b y) || (decide (b = y) && directLt gs x a)

def via (gs : List Fact) (x y : Atom) : Fact → Bool
  | .lt a b => directLe gs x a && directLe gs b y
  | .le a b => through gs x y a b
  | .eq a b => through gs x y a b || through gs x y b a
  | .lastIndex i n | .countdown i n => decide (i = x) && decide (n = y)
  | _ => false

def lt (gs : List Fact) (x y : Atom) : Bool :=
  directLt gs x y ||
    (decide (x = .num 0) && directLe gs x y && nonzero gs y) ||
    gs.any (via gs x y)

def discrete (gs : List Fact) : Atom → Atom → Bool
  | .num i, y => lt gs (.num (i - 1)) y
  | x, .num i => lt gs x (.num (i + 1))
  | _, _ => false

def viaLe (gs : List Fact) (x y : Atom) : Fact → Bool
  | .le a b => directLe gs x a && directLe gs b y
  | .lastIndex i n => decide (x = .num 0) && decide (y = i) && lt gs (.num 0) n
  | _ => false

def le (gs : List Fact) (x y : Atom) : Bool :=
  directLe gs x y || lt gs x y || discrete gs x y || gs.any (viaLe gs x y)

def bounded : Fact → Bool
  | .depthBelow n => decide (n ≤ depthLimit)
  | _ => false

-- A constant operand can use its exact size. For two variable lengths
-- try an even split. Any split justifies the same addition rule.
def allowance (limit : Int) : Atom → Atom → Int
  | .num x, _ => x
  | _, .num y => limit - y
  | _, _ => limit / 2

def differs (gs : List Fact) (x y : Atom) : Bool :=
  (decide (y = .num 0) && nonzero gs x) || (decide (x = .num 0) && nonzero gs y) ||
    lt gs x y || lt gs y x || decide (Fact.ne x y ∈ gs) || decide (Fact.ne y x ∈ gs)

def bound (gs : List Fact) : Bound → Bool
  | .le a b => le gs a b
  | .lt a b => lt gs a b
  | .eq a b => le gs a b && le gs b a
  | .ne a b => differs gs a b

def operation (gs : List Fact) : Op → Bool
  | .deref x | .invoke x | .mapStore x | .comparable x | .assertion x
  | .divide x => nonzero gs x
  | .index i size => le gs (.num 0) i && lt gs i size
  | .slice lo hi cap => le gs (.num 0) lo && le gs lo hi && le gs hi cap
  | .make size cap stride =>
      le gs (.num 0) size && le gs size cap && le gs cap (.num (capacityLimit maxBytes stride))
  | .extend x y stride =>
      let limit := capacityLimit growthBytes stride
      let left := allowance limit x y
      le gs (.num 0) x && le gs (.num 0) y &&
        le gs x (.num left) && le gs y (.num (limit - left))
  | .shift n => le gs (.num 0) n
  | .canIncrement i => lt gs i (.num 9223372036854775807)
  | .require b => bound gs b
  | .panic => false

def iteration (gs : List Fact) : Iteration → Bool
  | .increment bound => le gs bound (.num 9223372036854775807)
  | .decrease before after => le gs (.num 0) after && lt gs after before
  | .unchecked => false
  | _ => true

def effect (e : Site) : Bool :=
  match e.act with
  | .observe op => operation e.guards op
  | .publish _ x => nonzero e.guards x
  | .foreign _ => true
  | .call dst => decide (dst < e.node) || (decide (dst < radix) && e.guards.any bounded)
  | .nest dst => decide (dst < e.node)
  | .again it => iteration e.guards it

def site (e : Site) : Bool := nonzero e.guards (.num 0) || effect e

variable {gs : List Fact} {ρ : Env} {depth : Nat} {h : History} {x y : Atom}

theorem Context.directLt_sound (ctx : Context gs ρ depth h) (p : directLt gs x y) :
    x.read ρ < y.read ρ := by
  cases x <;> cases y <;> simp only [directLt, decide_eq_true_eq] at p
  · exact p
  all_goals exact ctx.facts _ p

theorem Context.directLe_sound (ctx : Context gs ρ depth h) (p : directLe gs x y) :
    x.read ρ ≤ y.read ρ := by
  simp only [directLe, Bool.or_eq_true, decide_eq_true_eq] at p
  rcases p with (((rfl | hLess) | hLe) | hEq) | hEq
  · exact Int.le_refl _
  · exact Int.le_of_lt (ctx.directLt_sound hLess)
  · exact ctx.facts _ hLe
  · have hEqual : x.read ρ = y.read ρ := ctx.facts _ hEq
    exact hEqual ▸ Int.le_refl _
  · have hEqual : y.read ρ = x.read ρ := ctx.facts _ hEq
    exact hEqual ▸ Int.le_refl _

theorem Context.nonzero_sound (ctx : Context gs ρ depth h) (p : nonzero gs x) :
    x.read ρ ≠ 0 := by
  simp only [nonzero, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at p
  rcases p with (((hPos | hNeg) | hNe) | hNe) | ⟨g, hGuard, hTransfer⟩
  · have hPositive : 0 < x.read ρ := ctx.directLt_sound hPos
    exact Int.ne_of_gt hPositive
  · have hNegative : x.read ρ < 0 := ctx.directLt_sound hNeg
    exact Int.ne_of_lt hNegative
  · exact ctx.facts _ hNe
  · have hRev : (0 : Int) ≠ x.read ρ := ctx.facts _ hNe
    exact hRev.symm
  cases g <;> simp only [transfers, decide_eq_true_eq, Bool.false_eq_true] at hTransfer
  case fromSlot k v =>
    have hRead : v.read ρ ≠ 0 ∨ h k := ctx.facts _ hGuard
    exact hTransfer ▸ hRead.resolve_right (ctx.clean k)

theorem Context.through_sound (ctx : Context gs ρ depth h) {a b : Atom}
    (hBound : a.read ρ ≤ b.read ρ) (p : through gs x y a b) : x.read ρ < y.read ρ := by
  simp only [through, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at p
  rcases p with ⟨rfl, hRight⟩ | ⟨rfl, hLeft⟩
  · exact Int.lt_of_le_of_lt hBound (ctx.directLt_sound hRight)
  · exact Int.lt_of_lt_of_le (ctx.directLt_sound hLeft) hBound

theorem Context.lastIndex_read (ctx : Context gs ρ depth h) {i n : Atom}
    (member : Fact.lastIndex i n ∈ gs) : i.read ρ = n.read ρ - 1 := by
  obtain ⟨hLo, hHi, hSub⟩ := ctx.facts _ member
  exact hSub.trans (Int.bmod_eq_self_of_le (by omega) (by omega))

theorem Context.via_sound (ctx : Context gs ρ depth h) {g : Fact}
    (hg : g ∈ gs) (p : via gs x y g) : x.read ρ < y.read ρ := by
  cases g <;> simp only [via, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, decide_eq_true_eq] at p
  case lt a b =>
    have hMiddle : a.read ρ < b.read ρ := ctx.facts _ hg
    have hLeft := Int.lt_of_le_of_lt (ctx.directLe_sound p.1) hMiddle
    exact Int.lt_of_lt_of_le hLeft (ctx.directLe_sound p.2)
  case le a b =>
    have hMiddle : a.read ρ ≤ b.read ρ := ctx.facts _ hg
    exact ctx.through_sound hMiddle p
  case eq a b =>
    have hSame : a.read ρ = b.read ρ := ctx.facts _ hg
    have hForward : a.read ρ ≤ b.read ρ := by omega
    have hReverse : b.read ρ ≤ a.read ρ := by omega
    exact p.elim (ctx.through_sound hForward) (ctx.through_sound hReverse)
  case countdown i n =>
    obtain ⟨rfl, rfl⟩ := p
    obtain ⟨hLo, hHi, hChain⟩ := ctx.facts _ hg
    exact hChain.lt_bound hLo hHi
  case lastIndex i n =>
    obtain ⟨rfl, rfl⟩ := p
    have hRead := ctx.lastIndex_read hg
    omega

theorem Context.lt_sound (ctx : Context gs ρ depth h) (p : lt gs x y) :
    x.read ρ < y.read ρ := by
  simp only [lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at p
  rcases p with (hDirect | ⟨⟨rfl, hLe⟩, hNe⟩) | ⟨g, hg, hVia⟩
  · exact ctx.directLt_sound hDirect
  · have hNonnegative : 0 ≤ y.read ρ := ctx.directLe_sound hLe
    have hNonzero := ctx.nonzero_sound hNe
    change 0 < y.read ρ
    omega
  · exact ctx.via_sound hg hVia

theorem Context.le_sound (ctx : Context gs ρ depth h) (p : le gs x y) :
    x.read ρ ≤ y.read ρ := by
  simp only [le, Bool.or_eq_true, List.any_eq_true] at p
  rcases p with ((hDirect | hStrict) | hDiscrete) | ⟨edge, hMember, hVia⟩
  · exact ctx.directLe_sound hDirect
  · exact Int.le_of_lt (ctx.lt_sound hStrict)
  · cases x <;> cases y <;> simp only [discrete, Bool.false_eq_true] at hDiscrete
    all_goals
      have hBound := ctx.lt_sound hDiscrete
      simp only [Atom.read] at hBound ⊢
      omega
  cases edge <;> simp only [viaLe, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hVia
  case le a b =>
    calc
      x.read ρ ≤ a.read ρ := ctx.directLe_sound hVia.1
      _ ≤ b.read ρ := ctx.facts _ hMember
      _ ≤ y.read ρ := ctx.directLe_sound hVia.2
  case lastIndex i n =>
    obtain ⟨⟨rfl, rfl⟩, hGt⟩ := hVia
    have hNonempty : 0 < n.read ρ := ctx.lt_sound hGt
    have hRead := ctx.lastIndex_read hMember
    change 0 ≤ _
    omega

theorem Context.differs_sound (ctx : Context gs ρ depth h) (p : differs gs x y) :
    x.read ρ ≠ y.read ρ := by
  simp only [differs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at p
  rcases p with ((((⟨rfl, hx⟩ | ⟨rfl, hy⟩) | hLt) | hGt) | hNe) | hNe
  · exact ctx.nonzero_sound hx
  · have hNonzero : y.read ρ ≠ 0 := ctx.nonzero_sound hy
    exact fun hSame => hNonzero hSame.symm
  · exact Int.ne_of_lt (ctx.lt_sound hLt)
  · exact Int.ne_of_gt (ctx.lt_sound hGt)
  · exact ctx.facts _ hNe
  · have hReverse : y.read ρ ≠ x.read ρ := ctx.facts _ hNe
    exact fun hSame => hReverse hSame.symm

theorem Context.operation_sound (ctx : Context gs ρ depth h) {op : Op} (p : operation gs op) :
    op.defined ρ := by
  cases op <;> simp only [operation, Bool.and_eq_true, Bool.false_eq_true] at p
  case index => exact ⟨ctx.le_sound p.1, ctx.lt_sound p.2⟩
  case slice => exact ⟨ctx.le_sound p.1.1, ctx.le_sound p.1.2, ctx.le_sound p.2⟩
  case make n cap stride =>
    have hFit : cap.read ρ ≤ capacityLimit maxBytes stride := ctx.le_sound p.2
    have hBound := allocation_bound (by decide) (by decide) hFit
    exact ⟨ctx.le_sound p.1.1, ctx.le_sound p.1.2, hBound⟩
  case extend x y stride =>
    let limit := capacityLimit growthBytes stride
    let left := allowance limit x y
    have hLeft : x.read ρ ≤ left := ctx.le_sound p.1.2
    have hRight : y.read ρ ≤ limit - left := ctx.le_sound p.2
    have hFit : x.read ρ + y.read ρ ≤ limit := by omega
    obtain ⟨hLen, hBytes⟩ := allocation_bound (budget := growthBytes) (stride := stride)
      (by decide) (by decide) hFit
    have hRounded : 2 * ((x.read ρ + y.read ρ) * stride) + 32768 ≤ maxBytes := by
      unfold growthBytes at hBytes
      unfold maxBytes
      omega
    exact ⟨ctx.le_sound p.1.1.1, ctx.le_sound p.1.1.2, hLen, hRounded⟩
  case shift => exact ctx.le_sound p
  case canIncrement => exact ctx.lt_sound p
  case require b =>
    cases b <;> simp only [bound, Bool.and_eq_true] at p
    case le => exact ctx.le_sound p
    case lt => exact ctx.lt_sound p
    case eq => exact Int.le_antisymm (ctx.le_sound p.1) (ctx.le_sound p.2)
    case ne => exact ctx.differs_sound p
  all_goals exact ctx.nonzero_sound p

theorem Context.iteration_sound (ctx : Context gs ρ depth h) {it : Iteration} {r : Word}
    (p : iteration gs it) (active : it.active ρ r) : (it.advance ρ r).toNat < r.toNat := by
  cases it with
  | finite | external => exact decrement_progress active
  | increment bound =>
    have hBound : bound.read ρ ≤ 9223372036854775807 := ctx.le_sound p
    have hTest : (rising r).toInt < bound.read ρ := active
    exact increment_progress (Int.lt_of_lt_of_le hTest hBound)
  | decrease before after =>
    obtain ⟨hLo, hLt⟩ := Bool.and_eq_true_iff.mp p
    have hStart : before.read ρ = r.toNat := active
    have hNonnegative : 0 ≤ after.read ρ := ctx.le_sound hLo
    have hSmaller : after.read ρ < before.read ρ := ctx.lt_sound hLt
    have hToNat : (after.read ρ).toNat < r.toNat := by omega
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hToNat
  | decrement => exact countdown_progress active
  | halve => exact halve_progress active
  | unchecked => contradiction

theorem Context.bound_sound (ctx : Context gs ρ depth h) (p : gs.any bounded) :
    depth < depthLimit := by
  obtain ⟨g, hg, hBound⟩ := List.any_eq_true.mp p
  cases g <;> simp only [bounded, decide_eq_true_eq, Bool.false_eq_true] at hBound
  case depthBelow => exact Nat.lt_of_lt_of_le (ctx.facts _ hg) hBound

end Check
end GV.Runtime

namespace GV.Runtime
open Check

def Certified (code : Code) := ∀ e ∈ code, Check.site e = true

theorem certified {code : Code} (h : code.all Check.site = true) : Certified code :=
  List.all_eq_true.mp h

theorem append {left right : Code} (a : Certified left) (b : Certified right) :
    Certified (left ++ right) := by
  intro e he
  exact (List.mem_append.mp he).elim (a e) (b e)

private theorem checked {code : Code} (ok : Certified code) {seen : History}
    (clean : Clean seen) {s : Frame} {c : Choice} (en : Enabled code seen s c) :
    effect c.site = true := by
  have ctx : Context c.site.guards c.values s.depth seen := ⟨clean, en.2.2⟩
  have hSite := ok _ en.1
  simp only [Check.site, Bool.or_eq_true] at hSite
  have impossible : ¬ nonzero c.site.guards (.num 0) := by
    intro hZero
    exact ctx.nonzero_sound hZero rfl
  exact hSite.resolve_left impossible

theorem noBadPublication {code : Code} (ok : Certified code) {seen : History}
    (reached : Reachable code seen) : Clean seen := by
  induction reached with
  | initial => exact fun _ h => h
  | @send h s c key value _ enabled hAction hPrior =>
    have ctx : Context c.site.guards c.values s.depth h := ⟨hPrior, enabled.2.2⟩
    have hSite := checked ok hPrior enabled
    rw [effect, hAction] at hSite
    have hValue : value.read c.values ≠ 0 := ctx.nonzero_sound hSite
    intro k hBad
    exact hBad.elim (hPrior k) (fun h => hValue h.2)

private theorem rank_call {s : Frame} {dst : Nat} {initial : Word}
    (progress : dst < s.node ∨ dst < radix ∧ s.depth < depthLimit) :
    rank ⟨dst, childDepth s dst, initial⟩ < rank s := by
  have hFits : initial.toNat < radix := initial.isLt
  have hOuter : (depthLimit - childDepth s dst) * radix + dst <
      (depthLimit - s.depth) * radix + s.node := by
    by_cases hLower : dst < s.node
    · simp only [childDepth, if_pos hLower]
      omega
    have hGuard : dst < radix ∧ s.depth < depthLimit := progress.resolve_left hLower
    simp only [childDepth, if_neg hLower]
    unfold radix at *
    omega
  simp only [rank, radix] at *
  omega

private theorem rank_nest {s : Frame} {dst : Nat} {initial : Word} (hLower : dst < s.node) :
    rank ⟨dst, s.depth, initial⟩ < rank s := by
  have hFits : initial.toNat < radix := initial.isLt
  simp only [rank, radix] at *
  omega

def Progress (s : Frame) : LoopResult Frame Unit → Prop
  | .step next => rank next < rank s
  | .stop _ | .returned _ => True

theorem next_progress {code : Code} (ok : Certified code) {seen : History}
    (clean : Clean seen) {s : Frame} {c : Choice} (runs : running code seen s c) :
    Progress s (proceed s c) := by
  obtain ⟨en, active⟩ := runs
  have ctx : Context c.site.guards c.values s.depth seen := ⟨clean, en.2.2⟩
  have hSite := checked ok clean en
  unfold proceed
  unfold effect at hSite
  cases hAct : c.site.act <;> rw [hAct] at hSite active
  case call =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, en.2.1] at hSite
    have hCall := hSite.imp_right (fun h => And.intro h.1 (ctx.bound_sound h.2))
    exact rank_call hCall
  case nest =>
    have hLower := of_decide_eq_true hSite
    rw [en.2.1] at hLower
    exact rank_nest hLower
  case again it =>
    have hSmaller : (it.advance c.values s.remaining).toNat < s.remaining.toNat :=
      ctx.iteration_sound hSite active
    exact Nat.add_lt_add_left hSmaller _
  all_goals exact True.intro

end GV.Runtime

namespace GV.Runtime
open Check

theorem action_verified {code : Code} (ok : Certified code)
    {w : World} {o : Calls} (deps : imports code w o) {seen : History}
    (clean : Clean seen) {s : Frame} {c : Choice} (runs : running code seen s c) :
    vc w o (action s c) (Progress s) := by
  have ctx : Context c.site.guards c.values s.depth seen := ⟨clean, runs.1.2.2⟩
  have hProgress := next_progress ok clean runs
  have hEffect := checked ok clean runs.1
  unfold action
  cases hLib : c.site.act.library with
  | some id =>
    have hMeets := deps _ runs.1.1 id hLib
    exact ⟨True.intro, hMeets, True.intro, ⟨True.intro, rfl⟩, fun _ _ => ⟨True.intro, hProgress⟩⟩
  | none =>
    cases hAct : c.site.act
    case observe op =>
      rw [effect, hAct] at hEffect
      have hDefined : op.defined c.values := ctx.operation_sound hEffect
      exact ⟨hDefined, True.intro⟩
    all_goals exact ⟨True.intro, hProgress⟩

theorem sound {code : Code} (ok : Certified code) : TotalCorrect (program code) := by
  apply GV.verify
  intro w input o _ _ deps
  constructor
  · exact True.intro
  intro hStart
  have reached : Reachable code input.seen := by
    simpa only [program, eval, decide_eq_true_eq] using hStart
  have clean := noBadPublication ok reached
  have initial (s : Frame) : Inv (.pure true) (.pure (rank s : Int)) :=
    ⟨⟨True.intro, rfl⟩, True.intro, Int.ofNat_nonneg _⟩
  refine ⟨initial input.start, ?_⟩
  intro i s _
  refine ⟨True.intro, ?_, ?_⟩
  · intro hEnabled
    have runs : running code input.seen s (input.choose i) := by
      simpa only [eval, decide_eq_true_eq] using hEnabled
    have hStep := action_verified ok deps clean runs
    -- Progress concerns just the back edge. The loop invariant and the
    -- success postcondition are independent of the chosen observation.
    refine Eq.mpr ?_ hStep
    congr 1
    funext result
    cases result with
    | step t => simp only [Progress, eval, initial, true_and, Int.ofNat_lt]
    | stop | returned => simp [Progress, program, vc, safe, claim, eval]
  · intro _
    exact ⟨True.intro, True.intro, rfl⟩

end GV.Runtime
