import GoVerify

/-!
The heap model of the runtime check. Unlike `GV.Runtime`, which joins every
value of a struct field across all objects, this model executes a fragment
against a heap of objects. Each location holds a value and a permission
share on the ledger of the current frame:

* a load needs a positive share and a store needs the full share;
* an allocation returns a fresh object and grants the full share of its
  fields;
* a library call that writes nothing changes no location, and one that
  writes changes only locations the frame holds in full;
* a local call lends the callee a read share of what it reads and the full
  share of what it writes, as its contract states, and gets them back.

A program is a list of functions, and a body is a list of blocks with
jumps, branches and returns. The translator supplies each function's
contract and the knowledge at each block entry; the checker confirms them,
so they add no trust. `programSound` composes the per-function checks.

Values are integers, and zero is nil. Facts about values come from the
execution, not from the translator: a field stays non-nil across a read-only
call because the call cannot write it.
-/

namespace GV.Heap

abbrev Val := Int
abbrev Regs := Nat → Int

structure State where
  heap : Loc → Int
  own : Loc → Nat
  cap : Loc → Nat
  regs : Regs
  next : Nat

def State.readable (s : State) (l : Loc) : Prop := 0 < s.own l
def State.full (s : State) (l : Loc) : Prop := 0 < s.own l ∧ s.own l = s.cap l

instance (s : State) (l : Loc) : Decidable (s.readable l) := by
  unfold State.readable; infer_instance
instance (s : State) (l : Loc) : Decidable (s.full l) := by
  unfold State.full; infer_instance

-- Objects at or after `next` are unallocated, so this frame holds no share
-- of them. Object zero stands for nil and is never allocated.
structure State.WF (s : State) : Prop where
  positive : 0 < s.next
  -- A capacity of at least two lets a frame lend a read share that is not full.
  capacity : ∀ l, 2 ≤ s.cap l
  fresh : ∀ l : Loc, s.next ≤ l.1 → s.own l = 0

-- The location a pointer register and a field (or element) name.
def State.loc (s : State) (ptr field : Nat) : Loc := ((s.regs ptr).toNat, field)

def update (r : Regs) (d : Nat) (v : Int) : Regs := fun i => if i = d then v else r i

-- Facts about integer registers. They mention only registers, so memory
-- operations keep them.
inductive IFact where
  -- regs a + c ≤ regs b
  | le (a b : Nat) (c : Int)
  -- c ≤ regs a
  | lo (a : Nat) (c : Int)
  -- regs a ≤ c
  | hi (a : Nat) (c : Int)
  -- regs t is nonzero exactly when regs a < regs b, or regs a ≤ regs b
  -- when not strict.
  | test (t a b : Nat) (strict : Bool)
  deriving DecidableEq, Repr

def IFact.holds (r : Regs) : IFact → Prop
  | .le a b c => r a + c ≤ r b
  | .lo a c => c ≤ r a
  | .hi a c => r a ≤ c
  | .test t a b strict => (r t ≠ 0 ↔ if strict then r a < r b else r a ≤ r b)

instance (r : Regs) (x : IFact) : Decidable (x.holds r) := by
  cases x <;> unfold IFact.holds <;> infer_instance

def IFact.mentions (d : Nat) : IFact → Bool
  | .le a b _ => a = d || b = d
  | .lo a _ => a = d
  | .hi a _ => a = d
  | .test t a b _ => t = d || a = d || b = d

def IFact.ren (m : Nat → Nat) : IFact → IFact
  | .le a b c => .le (m a) (m b) c
  | .lo a c => .lo (m a) c
  | .hi a c => .hi (m a) c
  | .test t a b strict => .test (m t) (m a) (m b) strict

def IFact.regs : IFact → List Nat
  | .le a b _ => [a, b]
  | .lo a _ => [a]
  | .hi a _ => [a]
  | .test t a b _ => [t, a, b]

-- Go int is 64 bits on every host.
def minInt : Int := -9223372036854775808
def maxInt : Int := 9223372036854775807

-- Two's complement wrapping of a 64-bit signed result.
def wrap (x : Int) : Int := (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

inductive Instr where
  | alloc (dst fields : Nat)
  | load (dst ptr field : Nat)
  | store (ptr field src : Nat)
  | havoc (dst : Nat)
  | deref (ptr : Nat)
  -- A library call whose specification writes nothing. Its result is
  -- arbitrary.
  | readCall (dst : Nat)
  -- A library call that may write any memory the frame holds in full.
  | writeCall (dst : Nat)
  -- A copy, as for an SSA phi on the edge into a block.
  | move (dst src : Nat)
  -- A call of local function g. Its contract says what the arguments lend.
  | call (dst g : Nat) (args : List Nat)
  -- An integer constant.
  | const (dst : Nat) (n : Int)
  -- A 64-bit int addition of a constant, which wraps on overflow.
  | addc (dst a : Nat) (n : Int)
  -- The length of a slice, string or map: an arbitrary int that is not
  -- negative.
  | len (dst : Nat)
  -- A comparison: one when it holds and zero otherwise.
  | cmp (dst a b : Nat) (strict : Bool)
  -- An index check: faults unless 0 ≤ regs i < regs n.
  | bound (i n : Nat)
  -- A slice bound check: faults unless 0 ≤ regs a ≤ regs b.
  | within (a b : Nat)
  -- An arbitrary int at least regs l, such as the capacity of a slice
  -- whose length is regs l.
  | above (dst l : Nat)
  -- Changes nothing. The checker adds a fact that follows from one step
  -- of reasoning over what it knows.
  | derive (f : IFact)
  deriving DecidableEq, Repr

-- The environment chooses results and the memory written by calls.
structure Env where
  val : Nat → Int
  heap : Nat → Loc → Int

def step (e : Env) (i : Nat) (s : State) : Instr → Option State
  | .alloc d n =>
    let o := s.next
    some { s with
      regs := update s.regs d o
      own := fun l => if l.1 = o ∧ l.2 < n then s.cap l else s.own l
      heap := fun l => if l.1 = o then 0 else s.heap l
      next := o + 1 }
  | .load d p f =>
    if s.regs p ≠ 0 ∧ s.readable (s.loc p f) then
      some { s with regs := update s.regs d (s.heap (s.loc p f)) }
    else none
  | .store p f v =>
    if s.regs p ≠ 0 ∧ s.full (s.loc p f) then
      some { s with heap := fun l => if l = s.loc p f then s.regs v else s.heap l }
    else none
  | .havoc d => some { s with regs := update s.regs d (e.val i) }
  | .deref p => if s.regs p ≠ 0 then some s else none
  | .readCall d => some { s with regs := update s.regs d (e.val i) }
  | .writeCall d =>
    some { s with
      heap := fun l => if s.full l then e.heap i l else s.heap l
      regs := update s.regs d (e.val i) }
  | .move d r => some { s with regs := update s.regs d (s.regs r) }
  -- Local calls run the callee; see Exec.
  | .call .. => none
  | .const d n => some { s with regs := update s.regs d n }
  | .addc d a n => some { s with regs := update s.regs d (wrap (s.regs a + n)) }
  | .len d =>
    let v := e.val i
    some { s with regs := update s.regs d (if 0 ≤ v ∧ v ≤ maxInt then v else 0) }
  | .cmp d a b strict =>
    let c := if strict then decide (s.regs a < s.regs b) else decide (s.regs a ≤ s.regs b)
    some { s with regs := update s.regs d (if c then 1 else 0) }
  | .bound x n => if 0 ≤ s.regs x ∧ s.regs x < s.regs n then some s else none
  | .within a b => if 0 ≤ s.regs a ∧ s.regs a ≤ s.regs b then some s else none
  | .above d l =>
    let v := e.val i
    some { s with regs := update s.regs d (if s.regs l ≤ v then v else s.regs l) }
  | .derive _ => some s

def run (e : Env) (i : Nat) (s : State) : List Instr → Option State
  | [] => some s
  | x :: xs =>
    match step e i s x with
    | some s' => run e (i + 1) s' xs
    | none => none

-- A fragment is safe when no choice of the environment makes it fault.
def Safe (pre : State → Prop) (code : List Instr) : Prop :=
  ∀ e s, s.WF → pre s → (run e 0 s code).isSome

/-! ## A certificate checker

The checker tracks what it knows about registers and locations named by a
pointer register and a field. Every location fact also records read access,
so allocation and read-only calls preserve it.
-/

structure Know where
  nonnil : List Nat
  read : List (Nat × Nat)
  full : List (Nat × Nat)
  filled : List (Nat × Nat)
  ints : List IFact
  deriving DecidableEq, Repr

def Know.holds (k : Know) (s : State) : Prop :=
  (∀ r ∈ k.nonnil, s.regs r ≠ 0) ∧
  (∀ a ∈ k.read, s.readable (s.loc a.1 a.2)) ∧
  (∀ a ∈ k.full, s.full (s.loc a.1 a.2)) ∧
  (∀ a ∈ k.filled, s.readable (s.loc a.1 a.2) ∧ s.heap (s.loc a.1 a.2) ≠ 0) ∧
  (∀ x ∈ k.ints, x.holds s.regs)

-- Assigning register d invalidates every fact that mentions it.
def Know.forget (k : Know) (d : Nat) : Know where
  nonnil := k.nonnil.filter (· ≠ d)
  read := k.read.filter (·.1 ≠ d)
  full := k.full.filter (·.1 ≠ d)
  filled := k.filled.filter (·.1 ≠ d)
  ints := k.ints.filter (!·.mentions d)

def fields (d n : Nat) : List (Nat × Nat) := (List.range n).map (fun f => (d, f))

-- After allocating n fields into register d.
def Know.allocated (k : Know) (d n : Nat) : Know :=
  let k := k.forget d
  ⟨d :: k.nonnil, fields d n ++ k.read, fields d n ++ k.full, k.filled, k.ints⟩

-- Facts about register src, restated for register d.
def copies (l : List (Nat × Nat)) (src d : Nat) : List (Nat × Nat) :=
  (l.filter (·.1 = src)).map (fun a => (d, a.2))

-- After copying register r into register d.
def Know.moved (k : Know) (d r : Nat) : Know :=
  if r = d then k else
  let k' := k.forget d
  ⟨if r ∈ k'.nonnil then d :: k'.nonnil else k'.nonnil, copies k'.read r d ++ k'.read,
    copies k'.full r d ++ k'.full, copies k'.filled r d ++ k'.filled,
    .le r d 0 :: .le d r 0 :: k'.ints⟩

-- What one step of reasoning gives from a list of integer facts: a weaker
-- form of a known fact, or a chain of two.
def ents (l : List IFact) : IFact → Bool
  | .lo a c => l.any fun x => match x with
    | .lo b c' => decide (b = a ∧ c ≤ c')
    | .le m b c2 => decide (b = a) && l.any fun y => match y with
      | .lo m' c1 => decide (m' = m ∧ c ≤ c1 + c2)
      | _ => false
    | _ => false
  | .hi a c => l.any fun x => match x with
    | .hi b c' => decide (b = a ∧ c' ≤ c)
    | .le b m c2 => decide (b = a) && l.any fun y => match y with
      | .hi m' c1 => decide (m' = m ∧ c1 - c2 ≤ c)
      | _ => false
    | _ => false
  | .le a b c => l.any fun x => match x with
    | .le a' m c1 => decide (a' = a) && (decide (m = b ∧ c ≤ c1) || l.any fun y => match y with
      | .le m' b' c2 => decide (m' = m ∧ b' = b ∧ c ≤ c1 + c2)
      | _ => false)
    | .hi a' h => decide (a' = a) && l.any fun y => match y with
      | .lo b' lo => decide (b' = b ∧ h + c ≤ lo)
      | _ => false
    | _ => false
  | .test .. => false

def Know.entails (k : Know) (f : IFact) : Bool := ents k.ints f

-- Adds integer facts.
def Know.add (k : Know) (l : List IFact) : Know := { k with ints := l ++ k.ints }

def Know.next (k : Know) : Instr → Option Know
  | .alloc d n => some (k.allocated d n)
  | .load d p f =>
    if p ∈ k.nonnil ∧ (p, f) ∈ k.read then
      let k' := k.forget d
      if (p, f) ∈ k.filled ∧ p ≠ d then some { k' with nonnil := d :: k'.nonnil }
      else some k'
    else none
  | .store p f v =>
    if p ∈ k.nonnil ∧ (p, f) ∈ k.full then
      -- Another register may alias p, so its facts about field f go.
      let kept := k.filled.filter (fun a => a.2 ≠ f)
      if v ∈ k.nonnil ∧ (p, f) ∈ k.read then some { k with filled := (p, f) :: kept }
      else some { k with filled := kept }
    else none
  | .havoc d => some (k.forget d)
  | .deref p =>
    if p ∈ k.nonnil ∨ k.entails (.lo p 1) ∨ k.entails (.hi p (-1)) then some k else none
  | .readCall d => some (k.forget d)
  | .writeCall d => some { k.forget d with filled := [] }
  | .move d r => some (k.moved d r)
  | .call .. => none
  | .const d n => some ((k.forget d).add [.lo d n, .hi d n])
  | .addc d a n =>
    if d ≠ a ∧ k.entails (.lo a (minInt - n)) ∧ k.entails (.hi a (maxInt - n)) then
      some ((k.forget d).add [.le a d n, .le d a (-n)])
    else some (k.forget d)
  | .len d => some ((k.forget d).add [.lo d 0, .hi d maxInt])
  | .cmp d a b strict =>
    if d ≠ a ∧ d ≠ b then some ((k.forget d).add [.test d a b strict])
    else some (k.forget d)
  | .bound x n => if k.entails (.lo x 0) ∧ k.entails (.le x n 1) then some k else none
  | .within a b => if k.entails (.lo a 0) ∧ k.entails (.le a b 0) then some k else none
  | .above d l =>
    if d ≠ l then some ((k.forget d).add [.le l d 0]) else some (k.forget d)
  | .derive f => if k.entails f then some (k.add [f]) else none

def check (k : Know) : List Instr → Bool
  | [] => true
  | x :: xs =>
    match k.next x with
    | some k' => check k' xs
    | none => false

/-! ## Soundness -/

theorem update_other {r : Regs} {d i : Nat} {v : Int} (h : i ≠ d) : update r d v i = r i := by
  simp [update, h]

theorem update_same {r : Regs} {d : Nat} {v : Int} : update r d v d = v := by
  simp [update]

-- An integer fact that does not mention d keeps its truth when d changes.
theorem ifact_update {x : IFact} {r : Regs} {d : Nat} {v : Int} (h : x.mentions d = false) :
    x.holds (update r d v) ↔ x.holds r := by
  cases x <;> simp only [IFact.mentions, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h <;>
    simp only [IFact.holds, update] <;> simp [h]

-- Facts that avoid register d survive any update of d.
theorem forget_holds {k : Know} {s : State} (h : k.holds s) (d : Nat) (v : Int) :
    (k.forget d).holds { s with regs := update s.regs d v } := by
  obtain ⟨hNil, hRead, hFull, hFilled, hInts⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Know.forget, List.mem_filter, decide_eq_true_eq] at hr
    simpa [update_other hr.2] using hNil r hr.1
  · intro a ha
    simp only [Know.forget, List.mem_filter, decide_eq_true_eq] at ha
    simpa [State.loc, update_other ha.2] using hRead a ha.1
  · intro a ha
    simp only [Know.forget, List.mem_filter, decide_eq_true_eq] at ha
    simpa [State.loc, update_other ha.2] using hFull a ha.1
  · intro a ha
    simp only [Know.forget, List.mem_filter, decide_eq_true_eq] at ha
    simpa [State.loc, update_other ha.2] using hFilled a ha.1
  · intro x hx
    simp only [Know.forget, List.mem_filter, Bool.not_eq_true'] at hx
    exact (ifact_update hx.2).mpr (hInts x hx.1)

theorem forget_sub {k : Know} {d : Nat} :
    (∀ r ∈ (k.forget d).nonnil, r ∈ k.nonnil) ∧ (∀ a ∈ (k.forget d).read, a ∈ k.read) := by
  constructor <;> intro x hx <;> simp only [Know.forget, List.mem_filter] at hx <;> exact hx.1

theorem mem_fields {d n : Nat} {a : Nat × Nat} (h : a ∈ fields d n) : a.1 = d ∧ a.2 < n := by
  simp only [fields, List.mem_map, List.mem_range] at h
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨rfl, hf⟩

-- A readable location belongs to an allocated object.
theorem readable_allocated {s : State} (wf : s.WF) {l : Loc} (h : s.readable l) : l.1 < s.next := by
  have hNot : ¬ s.next ≤ l.1 := fun hLe => by
    have hZero := wf.fresh l hLe
    unfold State.readable at h
    omega
  omega

-- Facts carry over to a state with the same registers that keeps every
-- readable location: its share, capacity and value.
theorem holds_transfer {k : Know} {s t : State} (hRegs : t.regs = s.regs)
    (hKeep : ∀ l, s.readable l → t.own l = s.own l ∧ t.cap l = s.cap l ∧ t.heap l = s.heap l)
    (h : k.holds s) : k.holds t := by
  obtain ⟨hNil, hRead, hFull, hFilled, hInts⟩ := h
  have hLoc : ∀ p f, t.loc p f = s.loc p f := by intro p f; simp [State.loc, hRegs]
  refine ⟨?_, ?_, ?_, ?_, fun x hx => hRegs ▸ hInts x hx⟩
  · intro r hr; rw [hRegs]; exact hNil r hr
  · intro a ha
    have hr := hRead a ha
    have hk := hKeep _ hr
    unfold State.readable at hr ⊢
    rw [hLoc, hk.1]; exact hr
  · intro a ha
    have hr := hFull a ha
    have hk := hKeep _ hr.1
    unfold State.full at hr ⊢
    rw [hLoc, hk.1, hk.2.1]; exact hr
  · intro a ha
    have hr := hFilled a ha
    have hk := hKeep _ hr.1
    unfold State.readable at hr ⊢
    rw [hLoc, hk.1, hk.2.2]; exact hr

theorem alloc_sound {k : Know} {s : State} (e : Env) (i d n : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.alloc d n) = some s' ∧ s'.WF ∧
      (k.allocated d n).holds s' := by
  let m : State := { s with regs := update s.regs d s.next }
  let s' : State := { s with
    regs := update s.regs d s.next
    own := fun l => if l.1 = s.next ∧ l.2 < n then s.cap l else s.own l
    heap := fun l => if l.1 = s.next then 0 else s.heap l
    next := s.next + 1 }
  have hStep : step e i s (.alloc d n) = some s' := rfl
  have hWF : s'.WF := by
    refine ⟨by simp [s'], wf.capacity, ?_⟩
    intro l hl
    have hNe : l.1 ≠ s.next := by simp [s'] at hl; omega
    have hOld : s.next ≤ l.1 := by simp [s'] at hl; omega
    simp [s', hNe, wf.fresh l hOld]
  have hBase : (k.forget d).holds s' := by
    refine holds_transfer (s := m) (t := s') rfl ?_ (forget_holds h d s.next)
    intro l hl
    have hLt : l.1 < s.next := readable_allocated wf hl
    have hNe : l.1 ≠ s.next := by omega
    simp [s', m, hNe]
  have hRegD : s'.regs d = s.next := by simp [s', update_same]
  have hLocD : ∀ f, s'.loc d f = (s.next, f) := by
    intro f; simp [State.loc, hRegD]
  have hNew : ∀ a ∈ fields d n, s'.full (s'.loc a.1 a.2) := by
    intro a ha
    obtain ⟨hd, hf⟩ := mem_fields ha
    rw [hd, hLocD]
    have hPos : 0 < s.cap (s.next, a.2) := by have := wf.capacity (s.next, a.2); omega
    simp [State.full, s', hf, hPos]
  obtain ⟨bNil, bRead, bFull, bFilled, bInts⟩ := hBase
  refine ⟨s', hStep, hWF, ?_, ?_, ?_, bFilled, bInts⟩
  · intro r hr
    simp only [Know.allocated, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [hRegD]; exact_mod_cast Nat.pos_iff_ne_zero.mp wf.positive
    · exact bNil r hr
  · intro a ha
    simp only [Know.allocated, List.mem_append] at ha
    rcases ha with ha | ha
    · exact (hNew a ha).1
    · exact bRead a ha
  · intro a ha
    simp only [Know.allocated, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hNew a ha
    · exact bFull a ha

theorem load_sound {k k' : Know} {s : State} (e : Env) (i d p f : Nat) (wf : s.WF)
    (h : k.holds s) (hk : k.next (.load d p f) = some k') :
    ∃ s', step e i s (.load d p f) = some s' ∧ s'.WF ∧ k'.holds s' := by
  simp only [Know.next] at hk
  by_cases hOk : p ∈ k.nonnil ∧ (p, f) ∈ k.read
  · rw [if_pos hOk] at hk
    have hPtr : s.regs p ≠ 0 := h.1 p hOk.1
    have hAcc : s.readable (s.loc p f) := h.2.1 _ hOk.2
    let s' : State := { s with regs := update s.regs d (s.heap (s.loc p f)) }
    have hStep : step e i s (.load d p f) = some s' := by
      simp [step, hPtr, hAcc, s']
    have hBase : (k.forget d).holds s' := forget_holds h d _
    refine ⟨s', hStep, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
    by_cases hFill : (p, f) ∈ k.filled ∧ p ≠ d
    · rw [if_pos hFill] at hk
      cases hk
      obtain ⟨bNil, bRest⟩ := hBase
      refine ⟨?_, bRest⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · show update s.regs r (s.heap (s.loc p f)) r ≠ 0
        rw [update_same]
        exact (h.2.2.2.1 _ hFill.1).2
      · exact bNil r hr
    · rw [if_neg hFill] at hk
      cases hk
      exact hBase
  · rw [if_neg hOk] at hk
    cases hk

theorem store_sound {k k' : Know} {s : State} (e : Env) (i p f v : Nat) (wf : s.WF)
    (h : k.holds s) (hk : k.next (.store p f v) = some k') :
    ∃ s', step e i s (.store p f v) = some s' ∧ s'.WF ∧ k'.holds s' := by
  simp only [Know.next] at hk
  by_cases hOk : p ∈ k.nonnil ∧ (p, f) ∈ k.full
  · rw [if_pos hOk] at hk
    obtain ⟨hNil, hRead, hFull, hFilled, hInts⟩ := h
    have hPtr : s.regs p ≠ 0 := hNil p hOk.1
    have hW : s.full (s.loc p f) := hFull _ hOk.2
    let s' : State := { s with heap := fun l => if l = s.loc p f then s.regs v else s.heap l }
    have hStep : step e i s (.store p f v) = some s' := by
      simp [step, hPtr, hW, s']
    have hLoc : ∀ q g, s'.loc q g = s.loc q g := fun _ _ => rfl
    have hKept : ∀ a ∈ k.filled.filter (fun a => a.2 ≠ f),
        s'.readable (s'.loc a.1 a.2) ∧ s'.heap (s'.loc a.1 a.2) ≠ 0 := by
      intro a ha
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      have hNe : s.loc a.1 a.2 ≠ s.loc p f := by
        intro hEq
        have := congrArg Prod.snd hEq
        simp [State.loc] at this
        exact ha.2 this
      have hr := hFilled a ha.1
      refine ⟨hr.1, ?_⟩
      show (if s.loc a.1 a.2 = s.loc p f then s.regs v else s.heap (s.loc a.1 a.2)) ≠ 0
      rw [if_neg hNe]
      exact hr.2
    refine ⟨s', hStep, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
    by_cases hNew : v ∈ k.nonnil ∧ (p, f) ∈ k.read
    · rw [if_pos hNew] at hk
      cases hk
      refine ⟨hNil, hRead, hFull, ?_, hInts⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · refine ⟨hRead _ hNew.2, ?_⟩
        show (if s.loc p f = s.loc p f then s.regs v else s.heap (s.loc p f)) ≠ 0
        rw [if_pos rfl]
        exact hNil v hNew.1
      · exact hKept a ha
    · rw [if_neg hNew] at hk
      cases hk
      exact ⟨hNil, hRead, hFull, hKept, hInts⟩
  · rw [if_neg hOk] at hk
    cases hk

theorem call_sound {k : Know} {s : State} (e : Env) (i d : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.readCall d) = some s' ∧ s'.WF ∧ (k.forget d).holds s' :=
  ⟨_, rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, forget_holds h d _⟩

theorem write_sound {k : Know} {s : State} (e : Env) (i d : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.writeCall d) = some s' ∧ s'.WF ∧
      ({ k.forget d with filled := [] } : Know).holds s' := by
  let s' : State := { s with
    heap := fun l => if s.full l then e.heap i l else s.heap l
    regs := update s.regs d (e.val i) }
  refine ⟨s', rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
  obtain ⟨bNil, bRead, bFull, _, bInts⟩ := forget_holds h d (e.val i)
  exact ⟨bNil, bRead, bFull, fun a ha => by simp at ha, bInts⟩

theorem mem_copies {l : List (Nat × Nat)} {r d : Nat} {a : Nat × Nat} (h : a ∈ copies l r d) :
    (r, a.2) ∈ l ∧ a.1 = d := by
  simp only [copies, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨b, ⟨hb, hr⟩, rfl⟩ := h
  have hEq : b = (r, b.2) := Prod.ext hr rfl
  exact ⟨hEq ▸ hb, rfl⟩

theorem move_sound {k : Know} {s : State} (e : Env) (i d r : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.move d r) = some s' ∧ s'.WF ∧ (k.moved d r).holds s' := by
  let s' : State := { s with regs := update s.regs d (s.regs r) }
  refine ⟨s', rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
  by_cases hSame : r = d
  · subst hSame
    have hRegs : s'.regs = s.regs := by
      funext j; by_cases hj : j = r <;> simp [s', update, hj]
    simp only [Know.moved, if_pos rfl]
    exact holds_transfer hRegs (fun _ _ => ⟨rfl, rfl, rfl⟩) h
  · simp only [Know.moved, if_neg hSame]
    have hBase := forget_holds h d (s.regs r)
    obtain ⟨bNil, bRead, bFull, bFilled, bInts⟩ := hBase
    have hReg : s'.regs d = s'.regs r := by simp [s', update, hSame]
    have hLoc : ∀ f, s'.loc d f = s'.loc r f := by intro f; simp [State.loc, hReg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hReg]; exact bNil r ‹_›
        · exact bNil x hx
      · exact bNil x hx
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨hm, hd⟩ := mem_copies ha
        rw [hd, hLoc]; exact bRead _ hm
      · exact bRead a ha
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨hm, hd⟩ := mem_copies ha
        rw [hd, hLoc]; exact bFull _ hm
      · exact bFull a ha
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨hm, hd⟩ := mem_copies ha
        rw [hd, hLoc]; exact bFilled _ hm
      · exact bFilled a ha
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · show s'.regs r + 0 ≤ s'.regs d; rw [hReg]; omega
      · show s'.regs d + 0 ≤ s'.regs r; rw [hReg]; omega
      · exact bInts x hx

-- One step of reasoning over true facts gives a true fact.
theorem ents_sound {l : List IFact} {r : Regs} (h : ∀ x ∈ l, x.holds r) {f : IFact}
    (he : ents l f = true) : f.holds r := by
  cases f with
  | lo a c =>
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp he
    have hxh := h x hx
    cases x with
    | lo b c' =>
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, hc⟩ := hp
      simp only [IFact.holds] at hxh ⊢; omega
    | le m b c2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hq⟩ := hp
      obtain ⟨y, hy, hq⟩ := List.any_eq_true.mp hq
      have hyh := h y hy
      cases y <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hq
      obtain ⟨rfl, hc⟩ := hq
      simp only [IFact.holds] at hxh hyh ⊢; omega
    | hi => simp at hp
    | test => simp at hp
  | hi a c =>
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp he
    have hxh := h x hx
    cases x with
    | hi b c' =>
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, hc⟩ := hp
      simp only [IFact.holds] at hxh ⊢; omega
    | le b m c2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hq⟩ := hp
      obtain ⟨y, hy, hq⟩ := List.any_eq_true.mp hq
      have hyh := h y hy
      cases y <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hq
      obtain ⟨rfl, hc⟩ := hq
      simp only [IFact.holds] at hxh hyh ⊢; omega
    | lo => simp at hp
    | test => simp at hp
  | le a b c =>
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp he
    have hxh := h x hx
    cases x with
    | le a' m c1 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hq⟩ := hp
      rcases hq with ⟨rfl, hc⟩ | hq
      · simp only [IFact.holds] at hxh ⊢; omega
      · obtain ⟨y, hy, hq⟩ := List.any_eq_true.mp hq
        have hyh := h y hy
        cases y <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hq
        obtain ⟨rfl, rfl, hc⟩ := hq
        simp only [IFact.holds] at hxh hyh ⊢; omega
    | hi a' hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hq⟩ := hp
      obtain ⟨y, hy, hq⟩ := List.any_eq_true.mp hq
      have hyh := h y hy
      cases y <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hq
      obtain ⟨rfl, hc⟩ := hq
      simp only [IFact.holds] at hxh hyh ⊢; omega
    | lo => simp at hp
    | test => simp at hp
  | test => simp [ents] at he

theorem add_holds {k : Know} {s : State} {l : List IFact} (h : k.holds s)
    (hl : ∀ x ∈ l, x.holds s.regs) : (k.add l).holds s := by
  obtain ⟨n, r, f, d, i⟩ := h
  refine ⟨n, r, f, d, fun x hx => ?_⟩
  simp only [Know.add, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hl x hx
  · exact i x hx

theorem wrap_id {x : Int} (h1 : minInt ≤ x) (h2 : x ≤ maxInt) : wrap x = x := by
  unfold wrap
  unfold minInt maxInt at *
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem step_sound {k k' : Know} {s : State} {x : Instr} (e : Env) (i : Nat)
    (wf : s.WF) (h : k.holds s) (hk : k.next x = some k') :
    ∃ s', step e i s x = some s' ∧ s'.WF ∧ k'.holds s' := by
  cases x with
  | alloc d n =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    exact alloc_sound e i d n wf h
  | load d p f => exact load_sound e i d p f wf h hk
  | store p f v => exact store_sound e i p f v wf h hk
  | havoc d =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    exact ⟨_, rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, forget_holds h d _⟩
  | deref p =>
    simp only [Know.next] at hk
    split at hk
    · rename_i hp
      cases hk
      have hPtr : s.regs p ≠ 0 := by
        rcases hp with hp | hp | hp
        · exact h.1 p hp
        · have := ents_sound h.2.2.2.2 hp
          simp only [IFact.holds] at this
          omega
        · have := ents_sound h.2.2.2.2 hp
          simp only [IFact.holds] at this
          omega
      exact ⟨s, by simp [step, hPtr], wf, h⟩
    · cases hk
  | readCall d =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    exact call_sound e i d wf h
  | writeCall d =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    exact write_sound e i d wf h
  | move d r =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    exact move_sound e i d r wf h
  | call d g args => simp [Know.next] at hk
  | const d n =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    refine ⟨_, rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, add_holds (forget_holds h d n) ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simp [IFact.holds, update_same]
  | addc d a n =>
    simp only [Know.next] at hk
    have wf' : ({ s with regs := update s.regs d (wrap (s.regs a + n)) } : State).WF :=
      ⟨wf.positive, wf.capacity, wf.fresh⟩
    split at hk
    · rename_i hOk
      cases hk
      have hLo := ents_sound h.2.2.2.2 hOk.2.1
      have hHi := ents_sound h.2.2.2.2 hOk.2.2
      simp only [IFact.holds] at hLo hHi
      have hW : wrap (s.regs a + n) = s.regs a + n := wrap_id (by omega) (by omega)
      refine ⟨_, rfl, wf', add_holds (forget_holds h d _) ?_⟩
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      have hA : update s.regs d (wrap (s.regs a + n)) a = s.regs a := update_other (Ne.symm hOk.1)
      rcases hx with rfl | rfl
      · show update s.regs d (wrap (s.regs a + n)) a + n ≤ update s.regs d (wrap (s.regs a + n)) d
        rw [hA, update_same, hW]; omega
      · show update s.regs d (wrap (s.regs a + n)) d + -n ≤ update s.regs d (wrap (s.regs a + n)) a
        rw [hA, update_same, hW]; omega
    · cases hk
      exact ⟨_, rfl, wf', forget_holds h d _⟩
  | len d =>
    simp only [Know.next, Option.some.injEq] at hk
    subst hk
    refine ⟨_, rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, add_holds (forget_holds h d _) ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    have hm : (0 : Int) ≤ maxInt := by unfold maxInt; omega
    rcases hx with rfl | rfl <;> simp only [IFact.holds, update_same] <;> split <;> omega
  | cmp d a b strict =>
    simp only [Know.next] at hk
    have wf' : ({ s with regs := update s.regs d (if (if strict then decide (s.regs a < s.regs b)
        else decide (s.regs a ≤ s.regs b)) then 1 else 0) } : State).WF :=
      ⟨wf.positive, wf.capacity, wf.fresh⟩
    split at hk
    · rename_i hOk
      cases hk
      refine ⟨_, rfl, wf', add_holds (forget_holds h d _) ?_⟩
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx
      simp only [IFact.holds, update_same, update_other (Ne.symm hOk.1), update_other (Ne.symm hOk.2)]
      cases strict <;> simp <;> split <;> simp_all
    · cases hk
      exact ⟨_, rfl, wf', forget_holds h d _⟩
  | bound x n =>
    simp only [Know.next] at hk
    split at hk
    · rename_i hOk
      cases hk
      have hLo := ents_sound h.2.2.2.2 hOk.1
      have hLt := ents_sound h.2.2.2.2 hOk.2
      simp only [IFact.holds] at hLo hLt
      have hIn : 0 ≤ s.regs x ∧ s.regs x < s.regs n := ⟨hLo, by omega⟩
      exact ⟨s, by simp [step, hIn], wf, h⟩
    · cases hk
  | within a b =>
    simp only [Know.next] at hk
    split at hk
    · rename_i hOk
      cases hk
      have hLo := ents_sound h.2.2.2.2 hOk.1
      have hLe := ents_sound h.2.2.2.2 hOk.2
      simp only [IFact.holds] at hLo hLe
      have hIn : 0 ≤ s.regs a ∧ s.regs a ≤ s.regs b := ⟨hLo, by omega⟩
      exact ⟨s, by simp [step, hIn], wf, h⟩
    · cases hk
  | above d l =>
    simp only [Know.next] at hk
    have wf' : ({ s with regs := update s.regs d (if s.regs l ≤ e.val i then e.val i else s.regs l) } : State).WF :=
      ⟨wf.positive, wf.capacity, wf.fresh⟩
    split at hk
    · rename_i hOk
      cases hk
      refine ⟨_, rfl, wf', add_holds (forget_holds h d _) ?_⟩
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx
      simp only [IFact.holds, update_same, update_other (Ne.symm hOk)]
      split <;> omega
    · cases hk
      exact ⟨_, rfl, wf', forget_holds h d _⟩
  | derive f =>
    simp only [Know.next] at hk
    split at hk
    · rename_i hOk
      cases hk
      refine ⟨s, rfl, wf, add_holds h ?_⟩
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx
      exact ents_sound h.2.2.2.2 hOk
    · cases hk

theorem run_sound (e : Env) {code : List Instr} {k : Know} {s : State} {i : Nat}
    (wf : s.WF) (h : k.holds s) (hc : check k code = true) : (run e i s code).isSome := by
  induction code generalizing k s i with
  | nil => rfl
  | cons x xs ih =>
    simp only [check] at hc
    cases hk : k.next x with
    | none => rw [hk] at hc; cases hc
    | some k' =>
      rw [hk] at hc
      obtain ⟨s', hStep, wf', h'⟩ := step_sound e i wf h hk
      simp only [run, hStep]
      exact ih wf' h' hc

-- The certificate theorem: a checked fragment is safe from any state that
-- meets the initial knowledge.
theorem sound {k : Know} {code : List Instr} (hc : check k code = true) :
    Safe k.holds code :=
  fun e _ wf h => run_sound e wf h hc

/-! ## Programs

A program is a list of functions. A function body is a list of blocks, and
execution starts at block zero. A branch on register c goes to its first
target when c is nonzero, as for a test `p != nil` or a boolean condition.
Phi nodes become moves at the end of predecessor blocks. A return names the
result register.

Each function has a contract over its parameters, registers 0 to n - 1.
Its precondition states which parameters are non-nil and which fields it
reads, writes and expects non-nil. Its postcondition states facts about the
result, register 0 of the postcondition. A call lends the callee a read
share of each field it reads and the full share of each field it writes.
The callee keeps no share after it returns; the caller receives the
objects the callee allocated.
-/

inductive Term where
  | goto (target : Nat)
  | branch (c yes no : Nat)
  | ret (result : Nat)
  deriving DecidableEq, Repr

structure Block where
  code : List Instr
  term : Term
  deriving DecidableEq, Repr

abbrev Prog := List Block

structure Contract where
  params : Nat
  pre : Know
  post : Know
  deriving DecidableEq, Repr

-- The next block, or none at a return.
def follow (s : State) : Term → Option Nat
  | .goto b => some b
  | .branch c yes no => some (if s.regs c ≠ 0 then yes else no)
  | .ret _ => none

def Know.test (k : Know) (s : State) : Bool :=
  k.nonnil.all (fun r => decide (s.regs r ≠ 0)) &&
  k.read.all (fun a => decide (s.readable (s.loc a.1 a.2))) &&
  k.full.all (fun a => decide (s.full (s.loc a.1 a.2))) &&
  k.filled.all (fun a => decide (s.readable (s.loc a.1 a.2) ∧ s.heap (s.loc a.1 a.2) ≠ 0)) &&
  k.ints.all (fun x => decide (x.holds s.regs))

theorem test_holds {k : Know} {s : State} (h : k.test s = true) : k.holds s := by
  simp only [Know.test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨n, r⟩, f⟩, l⟩, i⟩ := h
  exact ⟨n, r, f, l, i⟩

theorem holds_test {k : Know} {s : State} (h : k.holds s) : k.test s = true := by
  obtain ⟨n, r, f, l, i⟩ := h
  simp only [Know.test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨n, r⟩, f⟩, l⟩, i⟩

-- The callee's registers hold the arguments.
def argRegs (s : State) (args : List Nat) : Regs := fun i =>
  match args[i]? with
  | some a => s.regs a
  | none => 0

def calleeLoc (s : State) (args : List Nat) (a : Nat × Nat) : Loc :=
  ((argRegs s args a.1).toNat, a.2)

def lent (c : Contract) (s : State) (args : List Nat) (l : Loc) : Nat :=
  if c.pre.full.any (fun a => decide (calleeLoc s args a = l)) then s.cap l
  else if c.pre.read.any (fun a => decide (calleeLoc s args a = l)) then 1 else 0

def entryState (c : Contract) (s : State) (args : List Nat) : State where
  heap := s.heap
  own := lent c s args
  cap := s.cap
  regs := argRegs s args
  next := s.next

-- The caller must hold what it lends: the full share of written fields and
-- a positive share of read ones.
def lendOk (c : Contract) (s : State) (args : List Nat) : Bool :=
  c.pre.full.all (fun a => decide (s.full (calleeLoc s args a))) &&
  c.pre.read.all (fun a => decide (s.readable (calleeLoc s args a)))

-- Entering a call faults unless the caller meets the callee's contract.
def enter (cs : List Contract) (g : Nat) (s : State) (args : List Nat) : Option State :=
  match cs[g]? with
  | none => none
  | some c =>
    if args.length = c.params ∧ lendOk c s args = true ∧ c.pre.test (entryState c s args) = true
    then some (entryState c s args) else none

-- The caller resumes with the callee's heap. It keeps its own shares of
-- older objects and takes the callee's shares of new ones.
def exit (s r : State) (d x : Nat) : State where
  heap := r.heap
  own := fun l => if l.1 < s.next then s.own l else r.own l
  cap := s.cap
  regs := update s.regs d (r.regs x)
  next := r.next

structure Config where
  block : Nat
  rest : List Instr
  state : State
  time : Nat

inductive Event where
  | here (c : Config)
  | done (result : State) (reg : Nat) (time : Nat)

/-- The events of an activation of function g that starts in state s0 at
time t0. Each instruction draws fresh choices from the environment, so a
call starts after the caller's time and the caller resumes after the
callee's last step. -/
inductive Exec (fs : List Prog) (cs : List Contract) (e : Env) :
    Nat → State → Nat → Event → Prop where
  | init {g s0 t0 prog blk} : fs[g]? = some prog → prog[0]? = some blk →
      Exec fs cs e g s0 t0 (.here ⟨0, blk.code, s0, t0⟩)
  | step {g s0 t0 b x xs s t s'} : Exec fs cs e g s0 t0 (.here ⟨b, x :: xs, s, t⟩) →
      step e t s x = some s' → Exec fs cs e g s0 t0 (.here ⟨b, xs, s', t + 1⟩)
  | call {g s0 t0 b d h args xs s t s1 r x t'} :
      Exec fs cs e g s0 t0 (.here ⟨b, .call d h args :: xs, s, t⟩) →
      enter cs h s args = some s1 → Exec fs cs e h s1 (t + 1) (.done r x t') →
      Exec fs cs e g s0 t0 (.here ⟨b, xs, exit s r d x, t' + 1⟩)
  | jump {g s0 t0 b s t prog blk b' blk'} : Exec fs cs e g s0 t0 (.here ⟨b, [], s, t⟩) →
      fs[g]? = some prog → prog[b]? = some blk → follow s blk.term = some b' →
      prog[b']? = some blk' → Exec fs cs e g s0 t0 (.here ⟨b', blk'.code, s, t⟩)
  | ret {g s0 t0 b s t prog blk x} : Exec fs cs e g s0 t0 (.here ⟨b, [], s, t⟩) →
      fs[g]? = some prog → prog[b]? = some blk → blk.term = .ret x →
      Exec fs cs e g s0 t0 (.done s x t)

-- What may go wrong at a configuration: an instruction faults, a call
-- breaks its contract or a jump misses its block.
def Config.ok (cs : List Contract) (e : Env) (prog : Prog) (c : Config) : Prop :=
  (∀ x xs, c.rest = x :: xs →
    (∀ d h args, x = .call d h args → (enter cs h c.state args).isSome) ∧
    ((∀ d h args, x ≠ .call d h args) → (step e c.time c.state x).isSome)) ∧
  (c.rest = [] → ∀ blk, prog[c.block]? = some blk →
    ∀ b', follow c.state blk.term = some b' → (prog[b']?).isSome)

-- Every activation that starts within its contract runs without faults.
def Faultless (fs : List Prog) (cs : List Contract) : Prop :=
  ∀ g prog c, fs[g]? = some prog → cs[g]? = some c →
    ∀ e s0 t0, s0.WF → c.pre.holds s0 → (prog[0]?).isSome ∧
      ∀ c', Exec fs cs e g s0 t0 (.here c') → c'.ok cs e prog

/-! ### The checker -/

def Know.ren (k : Know) (m : Nat → Nat) : Know :=
  ⟨k.nonnil.map m, k.read.map (fun a => (m a.1, a.2)), k.full.map (fun a => (m a.1, a.2)),
    k.filled.map (fun a => (m a.1, a.2)), k.ints.map (·.ren m)⟩

def Know.regs (k : Know) : List Nat :=
  k.nonnil ++ k.read.map (·.1) ++ k.full.map (·.1) ++ k.filled.map (·.1) ++ k.ints.flatMap (·.regs)

-- Facts about register 0 restated for register x.
def pick (l : List (Nat × Nat)) (x : Nat) : List (Nat × Nat) :=
  (l.filter (·.1 = 0)).map (fun a => (x, a.2))

def Know.result (k : Know) (x : Nat) : Know :=
  ⟨if 0 ∈ k.nonnil then [x] else [], pick k.read x, pick k.full x, pick k.filled x, []⟩

def Know.join (k k' : Know) : Know :=
  ⟨k.nonnil ++ k'.nonnil, k.read ++ k'.read, k.full ++ k'.full, k.filled ++ k'.filled,
    k.ints ++ k'.ints⟩

def Know.sub (k k' : Know) : Bool :=
  k'.nonnil.all (· ∈ k.nonnil) && k'.read.all (· ∈ k.read) &&
    k'.full.all (· ∈ k.full) && k'.filled.all (· ∈ k.filled) && k'.ints.all (· ∈ k.ints)

-- A field the callee may write loses its facts in every register, since
-- any of them may alias the written object.
def Know.dropWritten (k : Know) (c : Contract) : Know :=
  { k with filled := k.filled.filter (fun a => !c.pre.full.any (·.2 = a.2)) }

def Contract.wf (c : Contract) : Bool :=
  c.pre.regs.all (· < c.params) && c.pre.filled.all (· ∈ c.pre.read)

def Know.step (cs : List Contract) (k : Know) : Instr → Option Know
  | .call d g args =>
    match cs[g]? with
    | none => none
    | some c =>
      if args.length = c.params ∧ k.sub (c.pre.ren (args.getD · 0)) = true then
        some (((k.dropWritten c).forget d).join (c.post.result d))
      else none
  | x => k.next x

def Know.after (cs : List Contract) (k : Know) : List Instr → Option Know
  | [] => some k
  | x :: xs => (k.step cs x).bind (·.after cs xs)

def none₀ : Know := ⟨[], [], [], [], []⟩

def edge (prog : Prog) (inv : List Know) (k : Know) (b : Nat) : Bool :=
  decide (b < prog.length) && k.sub (inv.getD b none₀)

-- What a comparison in register c says on the edge where c is nonzero
-- (yes) or zero.
def branchFact (c : Nat) (yes : Bool) : IFact → Option IFact
  | .test t a b strict =>
    if t = c then some (match yes, strict with
      | true, true => .le a b 1
      | true, false => .le a b 0
      | false, true => .le b a 0
      | false, false => .le b a 1)
    else none
  | _ => none

def Know.taken (k : Know) (c : Nat) : Know :=
  { k with nonnil := c :: k.nonnil, ints := k.ints.filterMap (branchFact c true) ++ k.ints }

def Know.untaken (k : Know) (c : Nat) : Know :=
  { k with ints := k.ints.filterMap (branchFact c false) ++ k.ints }

def termOk (prog : Prog) (inv : List Know) (post : Know) (k : Know) : Term → Bool
  | .goto b => edge prog inv k b
  | .branch c yes no => edge prog inv (k.taken c) yes && edge prog inv (k.untaken c) no
  | .ret x => k.sub (post.result x)

def tailOk (cs : List Contract) (prog : Prog) (inv : List Know) (post : Know) (k : Know)
    (code : List Instr) (t : Term) : Bool :=
  match k.after cs code with
  | some k' => termOk prog inv post k' t
  | none => false

/-- The translator supplies the knowledge at the entry of each block, such
as a loop invariant. The checker confirms each block from its entry
knowledge and every edge into its target. -/
def checkFun (cs : List Contract) (prog : Prog) (inv : List Know) (c : Contract) : Bool :=
  decide (0 < prog.length) && c.pre.sub (inv.getD 0 none₀) &&
    (List.range prog.length).all fun b =>
      match prog[b]? with
      | some blk => tailOk cs prog inv c.post (inv.getD b none₀) blk.code blk.term
      | none => false

def checkAll (fs : List Prog) (cs : List Contract) (invs : List (List Know)) : Bool :=
  decide (fs.length = cs.length) &&
    (List.range fs.length).all fun g =>
      match fs[g]?, cs[g]? with
      | some prog, some c => c.wf && checkFun cs prog (invs.getD g []) c
      | _, _ => false

/-! ### Soundness of programs -/

-- A run from s to t changes no share of an older object, and no value of
-- one that s does not hold in full.
structure Frame (s t : State) : Prop where
  next : s.next ≤ t.next
  cap : t.cap = s.cap
  own : ∀ l : Loc, l.1 < s.next → t.own l = s.own l
  heap : ∀ l : Loc, l.1 < s.next → ¬ s.full l → t.heap l = s.heap l

theorem Frame.refl (s : State) : Frame s s := ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Frame.regs (s : State) (r : Regs) : Frame s { s with regs := r } :=
  ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Frame.trans {a b c : State} (h₁ : Frame a b) (h₂ : Frame b c) : Frame a c := by
  refine ⟨Nat.le_trans h₁.next h₂.next, h₂.cap.trans h₁.cap, ?_, ?_⟩
  · intro l hl
    rw [h₂.own l (Nat.lt_of_lt_of_le hl h₁.next), h₁.own l hl]
  · intro l hl hNot
    have hb : ¬ b.full l := by
      unfold State.full at hNot ⊢
      rw [h₁.own l hl, h₁.cap]; exact hNot
    rw [h₂.heap l (Nat.lt_of_lt_of_le hl h₁.next) hb, h₁.heap l hl hNot]

theorem step_frame {e : Env} {t : Nat} {s s' : State} {x : Instr}
    (h : step e t s x = some s') : Frame s s' := by
  cases x with
  | alloc d n =>
    simp only [step, Option.some.injEq] at h
    subst h
    refine ⟨Nat.le_succ _, rfl, ?_, ?_⟩
    · intro l hl
      have hNe : l.1 ≠ s.next := by omega
      simp [hNe]
    · intro l hl _
      have hNe : l.1 ≠ s.next := by omega
      simp [hNe]
  | load d p f =>
    simp only [step] at h
    split at h
    · cases h; exact Frame.regs _ _
    · cases h
  | store p f v =>
    simp only [step] at h
    split at h
    · rename_i hOk
      cases h
      refine ⟨Nat.le_refl _, rfl, fun _ _ => rfl, ?_⟩
      intro l _ hNot
      have hNe : l ≠ s.loc p f := fun hEq => hNot (hEq ▸ hOk.2)
      simp [hNe]
    · cases h
  | havoc d => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | deref p =>
    simp only [step] at h
    split at h
    · cases h; exact Frame.refl _
    · cases h
  | readCall d => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | writeCall d =>
    simp only [step, Option.some.injEq] at h
    subst h
    refine ⟨Nat.le_refl _, rfl, fun _ _ => rfl, ?_⟩
    intro l _ hNot
    simp [hNot]
  | move d r => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | call => simp [step] at h
  | const => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | addc => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | len => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | cmp => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | bound =>
    simp only [step] at h
    split at h
    · cases h; exact Frame.refl _
    · cases h
  | within =>
    simp only [step] at h
    split at h
    · cases h; exact Frame.refl _
    · cases h
  | above => simp only [step, Option.some.injEq] at h; subst h; exact Frame.regs _ _
  | derive => simp only [step, Option.some.injEq] at h; subst h; exact Frame.refl _

theorem sub_holds {k k' : Know} {s : State} (hs : k.sub k' = true) (h : k.holds s) :
    k'.holds s := by
  simp only [Know.sub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hN, hR⟩, hF⟩, hL⟩, hI⟩ := hs
  obtain ⟨n, r, f, l, i⟩ := h
  exact ⟨fun x hx => n x (hN x hx), fun a ha => r a (hR a ha),
    fun a ha => f a (hF a ha), fun a ha => l a (hL a ha), fun x hx => i x (hI x hx)⟩

theorem branch_holds {l : List IFact} {r : Regs} {c : Nat} {yes : Bool}
    (h : ∀ x ∈ l, x.holds r) (hc : (r c ≠ 0) = (yes = true)) :
    ∀ x ∈ l.filterMap (branchFact c yes) ++ l, x.holds r := by
  intro x hx
  simp only [List.mem_append, List.mem_filterMap] at hx
  rcases hx with ⟨y, hy, hb⟩ | hx
  · have hyh := h y hy
    cases y with
    | test t a b strict =>
      simp only [branchFact] at hb
      split at hb
      · rename_i ht
        subst ht
        cases hb
        simp only [IFact.holds] at hyh
        cases yes <;> cases strict <;> simp at hc <;> simp [IFact.holds] at hyh ⊢ <;> omega
      · cases hb
    | _ => simp [branchFact] at hb
  · exact h x hx

theorem taken_holds {k : Know} {s : State} {c : Nat} (h : k.holds s) (hc : s.regs c ≠ 0) :
    (k.taken c).holds s := by
  obtain ⟨n, r, f, l, i⟩ := h
  refine ⟨?_, r, f, l, branch_holds i (by simp [hc])⟩
  intro x hx
  simp only [Know.taken, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hc
  · exact n x hx

theorem untaken_holds {k : Know} {s : State} {c : Nat} (h : k.holds s) (hc : ¬ s.regs c ≠ 0) :
    (k.untaken c).holds s := by
  obtain ⟨n, r, f, l, i⟩ := h
  exact ⟨n, r, f, l, branch_holds i (by simp [hc])⟩

theorem join_holds {k k' : Know} {s : State} (h : k.holds s) (h' : k'.holds s) :
    (k.join k').holds s := by
  obtain ⟨n, r, f, l, i⟩ := h
  obtain ⟨n', r', f', l', i'⟩ := h'
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp only [Know.join, List.mem_append] at ha
  · rcases ha with ha | ha; exact n a ha; exact n' a ha
  · rcases ha with ha | ha; exact r a ha; exact r' a ha
  · rcases ha with ha | ha; exact f a ha; exact f' a ha
  · rcases ha with ha | ha; exact l a ha; exact l' a ha
  · rcases ha with ha | ha; exact i a ha; exact i' a ha

theorem step_prim {cs : List Contract} {k : Know} {x : Instr}
    (h : ∀ d g args, x ≠ .call d g args) : k.step cs x = k.next x := by
  cases x <;> first | rfl | exact absurd rfl (h _ _ _)

/-! #### Entering and leaving a call -/

theorem lent_pos {c : Contract} {s : State} {args : List Nat} {l : Loc}
    (hl : lendOk c s args = true) (h : 0 < lent c s args l) : s.readable l := by
  simp only [lendOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
  unfold lent at h
  split at h
  · rename_i hAny
    obtain ⟨a, ha, hEq⟩ := List.any_eq_true.mp hAny
    have hEq : calleeLoc s args a = l := of_decide_eq_true hEq
    exact hEq ▸ (hl.1 a ha).1
  · split at h
    · rename_i _ hAny
      obtain ⟨a, ha, hEq⟩ := List.any_eq_true.mp hAny
      have hEq : calleeLoc s args a = l := of_decide_eq_true hEq
      exact hEq ▸ hl.2 a ha
    · omega

-- The callee holds a full share only of a written field.
theorem lent_full {c : Contract} {s : State} {args : List Nat} {l : Loc} (wf : s.WF)
    (h : lent c s args l = s.cap l) : ∃ a ∈ c.pre.full, calleeLoc s args a = l := by
  have hCap := wf.capacity l
  unfold lent at h
  split at h
  · rename_i hAny
    obtain ⟨a, ha, hEq⟩ := List.any_eq_true.mp hAny
    exact ⟨a, ha, of_decide_eq_true hEq⟩
  · split at h <;> omega

theorem enter_spec {cs : List Contract} {g : Nat} {s s1 : State} {args : List Nat}
    (h : enter cs g s args = some s1) : ∃ c, cs[g]? = some c ∧ s1 = entryState c s args ∧
      args.length = c.params ∧ lendOk c s args = true ∧ c.pre.holds s1 := by
  unfold enter at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i hOk
      cases h
      exact ⟨c, hc, rfl, hOk.1, hOk.2.1, test_holds hOk.2.2⟩
    · cases h

theorem entry_wf {c : Contract} {s : State} {args : List Nat} (wf : s.WF)
    (hl : lendOk c s args = true) : (entryState c s args).WF := by
  refine ⟨wf.positive, wf.capacity, ?_⟩
  intro l hLe
  show lent c s args l = 0
  rcases Nat.eq_zero_or_pos (lent c s args l) with h0 | hPos
  · exact h0
  · have := readable_allocated wf (lent_pos hl hPos)
    simp [entryState] at hLe
    omega

theorem entry_full {c : Contract} {s : State} {args : List Nat} {l : Loc} (wf : s.WF)
    (hl : lendOk c s args = true) (h : (entryState c s args).full l) : s.full l := by
  obtain ⟨a, ha, hEq⟩ := lent_full wf h.2
  simp only [lendOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
  exact hEq ▸ hl.1 a ha

theorem getD_reg {args : List Nat} {i : Nat} {s : State} (h : i < args.length) :
    argRegs s args i = s.regs (args.getD i 0) := by
  simp [argRegs, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

theorem mem_regs {k : Know} :
    (∀ r ∈ k.nonnil, r ∈ k.regs) ∧ (∀ a ∈ k.read, a.1 ∈ k.regs) ∧
    (∀ a ∈ k.full, a.1 ∈ k.regs) ∧ (∀ a ∈ k.filled, a.1 ∈ k.regs) ∧
    (∀ x ∈ k.ints, ∀ r ∈ x.regs, r ∈ k.regs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [Know.regs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl ha)))
  · intro a ha; simp only [Know.regs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
  · intro a ha; simp only [Know.regs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))
  · intro a ha; simp only [Know.regs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
  · intro x hx r hr; simp only [Know.regs, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨x, hx, hr⟩

-- An integer fact means the same after renaming its registers between
-- register files that agree on them.
theorem ifact_ren {x : IFact} {f g : Regs} {m : Nat → Nat} (h : ∀ r ∈ x.regs, f r = g (m r)) :
    x.holds f ↔ (x.ren m).holds g := by
  cases x <;> simp only [IFact.regs, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [IFact.holds, IFact.ren] <;> simp only [h]

theorem ren_ints {k : Know} {m : Nat → Nat} {x : IFact} (h : x ∈ k.ints) :
    x.ren m ∈ (k.ren m).ints := List.mem_map_of_mem (f := (·.ren m)) h

theorem ren_read {k : Know} {m : Nat → Nat} {a : Nat × Nat} (h : a ∈ k.read) :
    (m a.1, a.2) ∈ (k.ren m).read := List.mem_map_of_mem (f := fun a => (m a.1, a.2)) h
theorem ren_full {k : Know} {m : Nat → Nat} {a : Nat × Nat} (h : a ∈ k.full) :
    (m a.1, a.2) ∈ (k.ren m).full := List.mem_map_of_mem (f := fun a => (m a.1, a.2)) h
theorem ren_filled {k : Know} {m : Nat → Nat} {a : Nat × Nat} (h : a ∈ k.filled) :
    (m a.1, a.2) ∈ (k.ren m).filled := List.mem_map_of_mem (f := fun a => (m a.1, a.2)) h
theorem ren_nonnil {k : Know} {m : Nat → Nat} {i : Nat} (h : i ∈ k.nonnil) :
    m i ∈ (k.ren m).nonnil := List.mem_map_of_mem (f := m) h

-- A caller that knows the renamed precondition can enter the call.
theorem enter_some {cs : List Contract} {g : Nat} {c : Contract} {k : Know} {s : State}
    {args : List Nat} (wf : s.WF) (hc : cs[g]? = some c) (hwf : c.wf = true)
    (hLen : args.length = c.params) (hk : k.holds s)
    (hSub : k.sub (c.pre.ren (args.getD · 0)) = true) :
    (enter cs g s args).isSome := by
  have hPre := sub_holds hSub hk
  obtain ⟨pN, pR, pF, pL, pI⟩ := hPre
  simp only [Contract.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨hBelow, hFilledRead⟩ := hwf
  obtain ⟨rN, rR, rF, rL, rI⟩ := mem_regs (k := c.pre)
  have hReg : ∀ i ∈ c.pre.regs, argRegs s args i = s.regs (args.getD i 0) :=
    fun i hi => getD_reg (hLen ▸ hBelow i hi)
  have hLoc : ∀ a : Nat × Nat, a.1 ∈ c.pre.regs →
      calleeLoc s args a = s.loc (args.getD a.1 0) a.2 := by
    intro a ha; simp [calleeLoc, State.loc, hReg a.1 ha]
  have hLend : lendOk c s args = true := by
    simp only [lendOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [hLoc a (rF a ha)]; exact pF _ (ren_full ha)
    · rw [hLoc a (rR a ha)]; exact pR _ (ren_read ha)
  have hEntryLoc : ∀ a : Nat × Nat, (entryState c s args).loc a.1 a.2 = calleeLoc s args a :=
    fun _ => rfl
  have hRead : ∀ a ∈ c.pre.read, (entryState c s args).readable (calleeLoc s args a) := by
    intro a ha
    show 0 < lent c s args _
    unfold lent
    split
    · have := wf.capacity (calleeLoc s args a); omega
    · rename_i hNo
      have hYes : c.pre.read.any (fun b => decide (calleeLoc s args b = calleeLoc s args a)) = true :=
        List.any_eq_true.mpr ⟨a, ha, decide_eq_true rfl⟩
      simp [hYes]
  have hPre1 : c.pre.holds (entryState c s args) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      show argRegs s args i ≠ 0
      rw [hReg i (rN i hi)]; exact pN _ (ren_nonnil hi)
    · intro a ha; rw [hEntryLoc]; exact hRead a ha
    · intro a ha
      rw [hEntryLoc]
      have hYes : c.pre.full.any (fun b => decide (calleeLoc s args b = calleeLoc s args a)) = true :=
        List.any_eq_true.mpr ⟨a, ha, decide_eq_true rfl⟩
      have hLent : lent c s args (calleeLoc s args a) = s.cap (calleeLoc s args a) := by
        simp [lent, hYes]
      have := wf.capacity (calleeLoc s args a)
      exact ⟨by show 0 < lent c s args _; omega, hLent⟩
    · intro a ha
      rw [hEntryLoc]
      refine ⟨hRead a (hFilledRead a ha), ?_⟩
      show s.heap (calleeLoc s args a) ≠ 0
      rw [hLoc a (rL a ha)]
      exact (pL _ (ren_filled ha)).2
    · intro x hx
      exact (ifact_ren (fun r hr => hReg r (rI x hx r hr))).mpr (pI _ (ren_ints hx))
  simp [enter, hc, hLen, hLend, holds_test hPre1]

theorem mem_pick {l : List (Nat × Nat)} {x : Nat} {a : Nat × Nat} (h : a ∈ pick l x) :
    a.1 = x ∧ ∀ y, (y, a.2) ∈ pick l y := by
  simp only [pick, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨b, ⟨hb, h0⟩, rfl⟩ := h
  refine ⟨rfl, fun y => ?_⟩
  simp only [pick, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨b, ⟨hb, h0⟩, rfl⟩

-- The caller's knowledge after a call.
theorem exit_sound {k : Know} {c : Contract} {s s1 r : State} {args : List Nat} {d x : Nat}
    (wf : s.WF) (hk : k.holds s) (hs1 : s1 = entryState c s args)
    (hl : lendOk c s args = true) (hr : r.WF) (hf : Frame s1 r)
    (hPost : (c.post.result x).holds r) :
    (exit s r d x).WF ∧ Frame s (exit s r d x) ∧
      (((k.dropWritten c).forget d).join (c.post.result d)).holds (exit s r d x) := by
  subst hs1
  have hNext : s.next ≤ r.next := hf.next
  have hCap : r.cap = s.cap := hf.cap
  have hFull1 : ∀ l, (entryState c s args).full l → s.full l := fun l h => entry_full wf hl h
  -- The heap changes only where the callee held the full share.
  have hHeap : ∀ l : Loc, l.1 < s.next → ¬ (entryState c s args).full l → r.heap l = s.heap l :=
    fun l h1 h2 => hf.heap l h1 h2
  refine ⟨⟨Nat.lt_of_lt_of_le wf.positive hNext, wf.capacity, ?_⟩, ⟨hNext, rfl, ?_, ?_⟩, ?_⟩
  · intro l hl
    have hOld : ¬ l.1 < s.next := by simp [exit] at hl; omega
    simp [exit, hOld, hr.fresh l (by simpa [exit] using hl)]
  · intro l hl; simp [exit, hl]
  · intro l hl hNot
    exact hHeap l hl (fun h => hNot (hFull1 l h))
  · let M : State := { exit s r d x with regs := s.regs }
    have hKeep : (k.dropWritten c).holds M := by
      obtain ⟨n, rd, fl, fd, i⟩ := hk
      refine ⟨n, ?_, ?_, ?_, i⟩
      · intro a ha
        have h1 := rd a ha
        have hOld := readable_allocated wf h1
        show 0 < (if _ then _ else _)
        simp only [State.loc] at hOld ⊢
        rw [if_pos hOld]; exact h1
      · intro a ha
        have h1 := fl a ha
        have hOld := readable_allocated wf h1.1
        simp only [State.full, State.loc] at h1 hOld ⊢
        show 0 < (if _ then _ else _) ∧ (if _ then _ else _) = s.cap _
        rw [if_pos hOld]; exact h1
      · intro a ha
        simp only [Know.dropWritten, List.mem_filter, Bool.not_eq_true',
          List.any_eq_false, decide_eq_true_eq] at ha
        have h1 := fd a ha.1
        have hOld := readable_allocated wf h1.1
        have hNotFull : ¬ (entryState c s args).full (s.loc a.1 a.2) := by
          intro hF
          obtain ⟨b, hb, hEq⟩ := lent_full wf hF.2
          have hField : b.2 = a.2 := by
            have := congrArg Prod.snd hEq; simpa [calleeLoc, State.loc] using this
          exact ha.2 b hb hField
        refine ⟨?_, ?_⟩
        · show 0 < (if _ then _ else _)
          simp only [State.loc] at hOld ⊢
          rw [if_pos hOld]; exact h1.1
        · show r.heap (s.loc a.1 a.2) ≠ 0
          rw [hHeap _ hOld hNotFull]; exact h1.2
    have hBase := forget_holds hKeep d (r.regs x)
    refine join_holds hBase ?_
    obtain ⟨pN, pR, pF, pL, _⟩ := hPost
    have hE : ∀ f, (exit s r d x).loc d f = r.loc x f := by
      intro f; simp [exit, State.loc, update_same]
    -- Shares of the result's fields carry over to the caller.
    have hReadable : ∀ L : Loc, r.readable L → (exit s r d x).readable L := by
      intro L hL
      show 0 < (if L.1 < s.next then s.own L else r.own L)
      split
      · rename_i hOld
        have hEq : r.own L = lent c s args L := hf.own L hOld
        have hPos : 0 < lent c s args L := by rw [← hEq]; exact hL
        exact lent_pos hl hPos
      · exact hL
    have hFullE : ∀ L : Loc, r.full L → (exit s r d x).full L := by
      intro L hL
      refine ⟨hReadable L hL.1, ?_⟩
      show (if L.1 < s.next then s.own L else r.own L) = s.cap L
      split
      · rename_i hOld
        have hEq : r.own L = lent c s args L := hf.own L hOld
        have h1 : (entryState c s args).full L := ⟨by show 0 < lent c s args L; rw [← hEq]; exact hL.1, by
          show lent c s args L = s.cap L
          rw [← hEq, hL.2, hCap]⟩
        exact (hFull1 L h1).2
      · rw [hL.2, hCap]
    refine ⟨?_, ?_, ?_, ?_, fun y hy => by simp [Know.result] at hy⟩
    · intro i hi
      simp only [Know.result] at hi
      split at hi
      · simp only [List.mem_singleton] at hi
        subst hi
        show update s.regs i (r.regs x) i ≠ 0
        rw [update_same]
        exact pN x (by simp [Know.result, *])
      · simp at hi
    · intro a ha
      obtain ⟨ha1, hx⟩ := mem_pick ha
      rw [ha1, hE]; exact hReadable _ (pR _ (hx x))
    · intro a ha
      obtain ⟨ha1, hx⟩ := mem_pick ha
      rw [ha1, hE]; exact hFullE _ (pF _ (hx x))
    · intro a ha
      obtain ⟨ha1, hx⟩ := mem_pick ha
      rw [ha1, hE]
      exact ⟨hReadable _ (pL _ (hx x)).1, (pL _ (hx x)).2⟩

/-! #### Composition -/

theorem fun_ok {fs : List Prog} {cs : List Contract} {invs : List (List Know)} {g : Nat}
    {prog : Prog} {c : Contract} (h : checkAll fs cs invs = true) (hp : fs[g]? = some prog)
    (hc : cs[g]? = some c) : c.wf = true ∧ checkFun cs prog (invs.getD g []) c = true := by
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hLt : g < fs.length := (List.getElem?_eq_some_iff.mp hp).1
  have := h.2 g hLt
  rw [hp, hc] at this
  simpa only [Bool.and_eq_true] using this

theorem fun_exists {fs : List Prog} {cs : List Contract} {invs : List (List Know)} {g : Nat}
    {c : Contract} (h : checkAll fs cs invs = true) (hc : cs[g]? = some c) :
    ∃ prog, fs[g]? = some prog := by
  simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
  have hLt : g < fs.length := h.1 ▸ (List.getElem?_eq_some_iff.mp hc).1
  exact ⟨fs[g], List.getElem?_eq_getElem hLt⟩

theorem block_ok {cs : List Contract} {prog : Prog} {inv : List Know} {c : Contract}
    (hc : checkFun cs prog inv c = true) {b : Nat} {blk : Block} (hb : prog[b]? = some blk) :
    tailOk cs prog inv c.post (inv.getD b none₀) blk.code blk.term = true := by
  simp only [checkFun, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have hLt : b < prog.length := (List.getElem?_eq_some_iff.mp hb).1
  have := hc.2 b hLt
  rw [hb] at this
  exact this

theorem edge_target {prog : Prog} {inv : List Know} {k : Know} {b : Nat} {s : State}
    (he : edge prog inv k b = true) (h : k.holds s) :
    ∃ blk, prog[b]? = some blk ∧ (inv.getD b none₀).holds s := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨prog[b], List.getElem?_eq_getElem he.1, sub_holds he.2 h⟩

theorem term_target {prog : Prog} {inv : List Know} {post k : Know} {s : State} {t : Term}
    {b : Nat} (ht : termOk prog inv post k t = true) (h : k.holds s) (hf : follow s t = some b) :
    ∃ blk, prog[b]? = some blk ∧ (inv.getD b none₀).holds s := by
  cases t with
  | goto g =>
    simp only [follow, Option.some.injEq] at hf
    subst hf
    exact edge_target ht h
  | branch c yes no =>
    simp only [termOk, Bool.and_eq_true] at ht
    simp only [follow, Option.some.injEq] at hf
    by_cases hc : s.regs c ≠ 0
    · rw [if_pos hc] at hf
      subst hf
      exact edge_target ht.1 (taken_holds h hc)
    · rw [if_neg hc] at hf
      subst hf
      exact edge_target ht.2 (untaken_holds h hc)
  | ret => simp [follow] at hf

-- What holds at each event of an activation that started within its contract.
def Good (cs : List Contract) (inv : List Know) (prog : Prog) (c : Contract) (s0 : State) :
    Event → Prop
  | .here cf => cf.state.WF ∧ Frame s0 cf.state ∧ ∃ blk k, prog[cf.block]? = some blk ∧
      k.holds cf.state ∧ tailOk cs prog inv c.post k cf.rest blk.term = true
  | .done r x _ => r.WF ∧ Frame s0 r ∧ (c.post.result x).holds r

theorem exec_good {fs : List Prog} {cs : List Contract} {invs : List (List Know)}
    (hAll : checkAll fs cs invs = true) {e : Env} {g : Nat} {s0 : State} {t0 : Nat} {ev : Event}
    (hx : Exec fs cs e g s0 t0 ev) : ∀ prog c, fs[g]? = some prog → cs[g]? = some c →
      s0.WF → c.pre.holds s0 → Good cs (invs.getD g []) prog c s0 ev := by
  induction hx with
  | @init g s0 t0 prog' blk hp hb =>
    intro prog c hp' hc wf hPre
    rw [hp] at hp'
    cases hp'
    have hFun := (fun_ok hAll hp hc).2
    have hEntry : c.pre.sub ((invs.getD g []).getD 0 none₀) = true := by
      simp only [checkFun, Bool.and_eq_true] at hFun; exact hFun.1.2
    exact ⟨wf, Frame.refl _, blk, _, hb, sub_holds hEntry hPre, block_ok hFun hb⟩
  | @step g s0 t0 b x xs s t s' _ hs ih =>
    intro prog c hp hc wf hPre
    obtain ⟨wfs, hFrame, blk, k, hb, hk, ht⟩ := ih prog c hp hc wf hPre
    have hPrim : ∀ d h args, x ≠ .call d h args := by
      rintro d h args rfl; simp [step] at hs
    simp only [tailOk, Know.after, step_prim hPrim] at ht
    cases hn : k.next x with
    | none => rw [hn] at ht; simp at ht
    | some k' =>
      rw [hn] at ht
      obtain ⟨s'', hStep, wf', h'⟩ := step_sound e t wfs hk hn
      rw [hs] at hStep
      cases hStep
      exact ⟨wf', hFrame.trans (step_frame hs), blk, k', hb, h', by simpa [tailOk] using ht⟩
  | @call g s0 t0 b d h args xs s t s1 r x t' _ hEnter _ ihCaller ihCallee =>
    intro prog c hp hc wf hPre
    obtain ⟨wfs, hFrame, blk, k, hb, hk, ht⟩ := ihCaller prog c hp hc wf hPre
    obtain ⟨ch, hch, hs1, _, hLend, hPre1⟩ := enter_spec hEnter
    obtain ⟨progh, hph⟩ := fun_exists hAll hch
    have wf1 : s1.WF := hs1 ▸ entry_wf wfs hLend
    obtain ⟨wfr, hFr, hPost⟩ := ihCallee progh ch hph hch wf1 hPre1
    simp only [tailOk, Know.after, Know.step, hch] at ht
    by_cases hOk : args.length = ch.params ∧ k.sub (ch.pre.ren (args.getD · 0)) = true
    · rw [if_pos hOk] at ht
      obtain ⟨wfE, hFE, hkE⟩ := exit_sound wfs hk hs1 hLend wfr (hs1 ▸ hFr) hPost
      exact ⟨wfE, hFrame.trans hFE, blk, _, hb, hkE, by simpa [tailOk] using ht⟩
    · rw [if_neg hOk] at ht; simp at ht
  | @jump g s0 t0 b s t prog' blk b' blk' _ hp hb hf hb' ih =>
    intro prog c hp' hc wf hPre
    rw [hp] at hp'
    cases hp'
    obtain ⟨wfs, hFrame, blk₀, k, hb₀, hk, ht⟩ := ih prog' c hp hc wf hPre
    rw [hb] at hb₀
    cases hb₀
    simp only [tailOk, Know.after] at ht
    obtain ⟨_, hTarget, hInv⟩ := term_target ht hk hf
    rw [hb'] at hTarget
    cases hTarget
    exact ⟨wfs, hFrame, blk', _, hb', hInv, block_ok (fun_ok hAll hp hc).2 hb'⟩
  | @ret g s0 t0 b s t prog' blk x _ hp hb hr ih =>
    intro prog c hp' hc wf hPre
    rw [hp] at hp'
    cases hp'
    obtain ⟨wfs, hFrame, blk₀, k, hb₀, hk, ht⟩ := ih prog' c hp hc wf hPre
    rw [hb] at hb₀
    cases hb₀
    simp only [tailOk, Know.after, hr, termOk] at ht
    exact ⟨wfs, hFrame, sub_holds ht hk⟩

/-- The certificate theorem for programs: if every function checks against
its contract, every activation that starts within its contract runs
without faults. In particular a call that the contract lets read a field
leaves it unchanged for the caller. -/
theorem programSound {fs : List Prog} {cs : List Contract} {invs : List (List Know)}
    (hAll : checkAll fs cs invs = true) : Faultless fs cs := by
  intro g prog c hp hc e s0 t0 wf hPre
  have hFun := fun_ok hAll hp hc
  have hLen : 0 < prog.length := by
    simp only [checkFun, Bool.and_eq_true, decide_eq_true_eq] at hFun; exact hFun.2.1.1
  refine ⟨by simp [List.getElem?_eq_getElem hLen], ?_⟩
  intro cf hx
  obtain ⟨wfs, _, blk, k, hb, hk, ht⟩ := exec_good hAll hx prog c hp hc wf hPre
  refine ⟨?_, ?_⟩
  · intro x xs hRest
    rw [hRest] at ht
    refine ⟨?_, ?_⟩
    · rintro d h args rfl
      simp only [tailOk, Know.after, Know.step] at ht
      cases hch : cs[h]? with
      | none => rw [hch] at ht; simp at ht
      | some ch =>
        rw [hch] at ht
        by_cases hOk : args.length = ch.params ∧ k.sub (ch.pre.ren (args.getD · 0)) = true
        · obtain ⟨progh, hph⟩ := fun_exists hAll hch
          exact enter_some wfs hch (fun_ok hAll hph hch).1 hOk.1 hk hOk.2
        · simp only [hOk, if_false] at ht; simp at ht
    · intro hPrim
      simp only [tailOk, Know.after, step_prim hPrim] at ht
      cases hn : k.next x with
      | none => rw [hn] at ht; simp at ht
      | some k' =>
        obtain ⟨s', hStep, _, _⟩ := step_sound e cf.time wfs hk hn
        rw [hStep]; rfl
  · intro hRest blk' hb' b' hf
    rw [hb] at hb'
    cases hb'
    rw [hRest] at ht
    simp only [tailOk, Know.after] at ht
    obtain ⟨_, hTarget, _⟩ := term_target ht hk hf
    rw [hTarget]; rfl

end GV.Heap
