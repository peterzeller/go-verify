import GoVerify

/-!
The heap model of the runtime check. Unlike `GV.Runtime`, which joins every
value of a struct field across all objects, this model executes a fragment
against a heap of objects. Each location holds a value and a permission
share on the ledger of the current frame:

* a load needs a positive share and a store needs the full share;
* an allocation returns a fresh object and grants the full share of its
  fields;
* a call that writes nothing preserves every location the frame can read,
  because nobody else can hold the full share of it;
* a call that may write memory can change every location.

A function body is a list of blocks with jumps, branches and returns. The
translator supplies the knowledge at each block entry, and the checker
confirms it on every edge.

Values are integers, and zero is nil. Facts about values come from the
execution, not from the translator: a field stays non-nil across a read-only
call because the call cannot write it.
-/

namespace GV.Heap

abbrev Val := Int
abbrev Regs := Nat → Val

structure State where
  heap : Loc → Val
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
  capacity : ∀ l, 0 < s.cap l
  fresh : ∀ l : Loc, s.next ≤ l.1 → s.own l = 0

-- The location a pointer register and a field (or element) name.
def State.loc (s : State) (ptr field : Nat) : Loc := ((s.regs ptr).toNat, field)

def update (r : Regs) (d : Nat) (v : Val) : Regs := fun i => if i = d then v else r i

inductive Instr where
  | alloc (dst fields : Nat)
  | load (dst ptr field : Nat)
  | store (ptr field src : Nat)
  | havoc (dst : Nat)
  | deref (ptr : Nat)
  -- A call whose specification writes nothing. Its result is arbitrary.
  | readCall (dst : Nat)
  -- A call that may write any memory lent to it.
  | writeCall (dst : Nat)
  -- A copy, as for an SSA phi on the edge into a block.
  | move (dst src : Nat)
  deriving DecidableEq, Repr

-- The environment chooses results and the memory written by calls.
structure Env where
  val : Nat → Val
  heap : Nat → Loc → Val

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
  | .readCall d =>
    some { s with
      heap := fun l => if s.readable l then s.heap l else e.heap i l
      regs := update s.regs d (e.val i) }
  | .writeCall d =>
    some { s with heap := e.heap i, regs := update s.regs d (e.val i) }
  | .move d r => some { s with regs := update s.regs d (s.regs r) }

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
  deriving DecidableEq, Repr

def Know.holds (k : Know) (s : State) : Prop :=
  (∀ r ∈ k.nonnil, s.regs r ≠ 0) ∧
  (∀ a ∈ k.read, s.readable (s.loc a.1 a.2)) ∧
  (∀ a ∈ k.full, s.full (s.loc a.1 a.2)) ∧
  (∀ a ∈ k.filled, s.readable (s.loc a.1 a.2) ∧ s.heap (s.loc a.1 a.2) ≠ 0)

-- Assigning register d invalidates every fact that mentions it.
def Know.forget (k : Know) (d : Nat) : Know where
  nonnil := k.nonnil.filter (· ≠ d)
  read := k.read.filter (·.1 ≠ d)
  full := k.full.filter (·.1 ≠ d)
  filled := k.filled.filter (·.1 ≠ d)

def fields (d n : Nat) : List (Nat × Nat) := (List.range n).map (fun f => (d, f))

-- After allocating n fields into register d.
def Know.allocated (k : Know) (d n : Nat) : Know :=
  let k := k.forget d
  ⟨d :: k.nonnil, fields d n ++ k.read, fields d n ++ k.full, k.filled⟩

-- Facts about register src, restated for register d.
def copies (l : List (Nat × Nat)) (src d : Nat) : List (Nat × Nat) :=
  (l.filter (·.1 = src)).map (fun a => (d, a.2))

-- After copying register r into register d.
def Know.moved (k : Know) (d r : Nat) : Know :=
  if r = d then k else
  let k' := k.forget d
  ⟨if r ∈ k'.nonnil then d :: k'.nonnil else k'.nonnil, copies k'.read r d ++ k'.read,
    copies k'.full r d ++ k'.full, copies k'.filled r d ++ k'.filled⟩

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
  | .deref p => if p ∈ k.nonnil then some k else none
  | .readCall d => some (k.forget d)
  | .writeCall d => some { k.forget d with filled := [] }
  | .move d r => some (k.moved d r)

def check (k : Know) : List Instr → Bool
  | [] => true
  | x :: xs =>
    match k.next x with
    | some k' => check k' xs
    | none => false

/-! ## Soundness -/

theorem update_other {r : Regs} {d i : Nat} {v : Val} (h : i ≠ d) : update r d v i = r i := by
  simp [update, h]

theorem update_same {r : Regs} {d : Nat} {v : Val} : update r d v d = v := by
  simp [update]

-- Facts that avoid register d survive any update of d.
theorem forget_holds {k : Know} {s : State} (h : k.holds s) (d : Nat) (v : Val) :
    (k.forget d).holds { s with regs := update s.regs d v } := by
  obtain ⟨hNil, hRead, hFull, hFilled⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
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
  obtain ⟨hNil, hRead, hFull, hFilled⟩ := h
  have hLoc : ∀ p f, t.loc p f = s.loc p f := by intro p f; simp [State.loc, hRegs]
  refine ⟨?_, ?_, ?_, ?_⟩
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
    have hPos : 0 < s.cap (s.next, a.2) := wf.capacity _
    simp [State.full, s', hf, hPos]
  obtain ⟨bNil, bRead, bFull, bFilled⟩ := hBase
  refine ⟨s', hStep, hWF, ?_, ?_, ?_, bFilled⟩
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
        exact (h.2.2.2 _ hFill.1).2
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
    obtain ⟨hNil, hRead, hFull, hFilled⟩ := h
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
      refine ⟨hNil, hRead, hFull, ?_⟩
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
      exact ⟨hNil, hRead, hFull, hKept⟩
  · rw [if_neg hOk] at hk
    cases hk

theorem call_sound {k : Know} {s : State} (e : Env) (i d : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.readCall d) = some s' ∧ s'.WF ∧ (k.forget d).holds s' := by
  let m : State := { s with regs := update s.regs d (e.val i) }
  let s' : State := { s with
    heap := fun l => if s.readable l then s.heap l else e.heap i l
    regs := update s.regs d (e.val i) }
  refine ⟨s', rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
  refine holds_transfer (s := m) (t := s') rfl ?_ (forget_holds h d _)
  intro l hl
  have hS : s.readable l := hl
  simp [s', m, hS]

theorem write_sound {k : Know} {s : State} (e : Env) (i d : Nat) (wf : s.WF) (h : k.holds s) :
    ∃ s', step e i s (.writeCall d) = some s' ∧ s'.WF ∧
      ({ k.forget d with filled := [] } : Know).holds s' := by
  let s' : State := { s with heap := e.heap i, regs := update s.regs d (e.val i) }
  refine ⟨s', rfl, ⟨wf.positive, wf.capacity, wf.fresh⟩, ?_⟩
  obtain ⟨bNil, bRead, bFull, _⟩ := forget_holds h d (e.val i)
  exact ⟨bNil, bRead, bFull, fun a ha => by simp at ha⟩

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
    obtain ⟨bNil, bRead, bFull, bFilled⟩ := hBase
    have hReg : s'.regs d = s'.regs r := by simp [s', update, hSame]
    have hLoc : ∀ f, s'.loc d f = s'.loc r f := by intro f; simp [State.loc, hReg]
    refine ⟨?_, ?_, ?_, ?_⟩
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
    by_cases hp : p ∈ k.nonnil
    · rw [if_pos hp] at hk
      cases hk
      have hPtr : s.regs p ≠ 0 := h.1 p hp
      exact ⟨s, by simp [step, hPtr], wf, h⟩
    · rw [if_neg hp] at hk
      cases hk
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

/-! ## Control flow

A function body is a list of blocks. Execution starts at block zero. A
branch on register c goes to its first target when c is nonzero, as for a
test `p != nil` or a boolean condition. Phi nodes become moves at the end
of predecessor blocks. Jumping to a missing block is a fault.
-/

inductive Term where
  | goto (target : Nat)
  | branch (c yes no : Nat)
  | ret
  deriving DecidableEq, Repr

structure Block where
  code : List Instr
  term : Term
  deriving DecidableEq, Repr

abbrev Prog := List Block

-- The next block, or none at a return.
def follow (s : State) : Term → Option Nat
  | .goto b => some b
  | .branch c yes no => some (if s.regs c ≠ 0 then yes else no)
  | .ret => none

structure Config where
  block : Nat
  rest : List Instr
  state : State
  time : Nat

inductive Reach (prog : Prog) (e : Env) (start : State) : Config → Prop where
  | init {blk} : prog[0]? = some blk → Reach prog e start ⟨0, blk.code, start, 0⟩
  | step {b x xs s t s'} : Reach prog e start ⟨b, x :: xs, s, t⟩ → step e t s x = some s' →
      Reach prog e start ⟨b, xs, s', t + 1⟩
  | jump {b s t blk b' blk'} : Reach prog e start ⟨b, [], s, t⟩ → prog[b]? = some blk →
      follow s blk.term = some b' → prog[b']? = some blk' →
      Reach prog e start ⟨b', blk'.code, s, t⟩

-- Every reachable instruction executes, and every jump finds its block.
def Faultless (prog : Prog) (pre : State → Prop) : Prop :=
  ∀ e start, start.WF → pre start → (∃ blk, prog[0]? = some blk) ∧
    ∀ c, Reach prog e start c →
      (∀ x xs, c.rest = x :: xs → (step e c.time c.state x).isSome) ∧
      (c.rest = [] → ∀ blk, prog[c.block]? = some blk →
        ∀ b', follow c.state blk.term = some b' → (prog[b']?).isSome)

/-! The translator supplies the knowledge at the entry of each block, such
as a loop invariant. The checker confirms each block from its entry
knowledge and every edge into its target. -/

def Know.sub (k k' : Know) : Bool :=
  k'.nonnil.all (· ∈ k.nonnil) && k'.read.all (· ∈ k.read) &&
    k'.full.all (· ∈ k.full) && k'.filled.all (· ∈ k.filled)

def Know.after (k : Know) : List Instr → Option Know
  | [] => some k
  | x :: xs => (k.next x).bind (·.after xs)

def none₀ : Know := ⟨[], [], [], []⟩

def edge (prog : Prog) (inv : List Know) (k : Know) (b : Nat) : Bool :=
  decide (b < prog.length) && k.sub (inv.getD b none₀)

def Know.taken (k : Know) (c : Nat) : Know := { k with nonnil := c :: k.nonnil }

def termOk (prog : Prog) (inv : List Know) (k : Know) : Term → Bool
  | .goto b => edge prog inv k b
  | .branch c yes no => edge prog inv (k.taken c) yes && edge prog inv k no
  | .ret => true

def tailOk (prog : Prog) (inv : List Know) (k : Know) (code : List Instr) (t : Term) : Bool :=
  match k.after code with
  | some k' => termOk prog inv k' t
  | none => false

def checkProg (prog : Prog) (inv : List Know) (entry : Know) : Bool :=
  decide (0 < prog.length) && entry.sub (inv.getD 0 none₀) &&
    (List.range prog.length).all fun b =>
      match prog[b]? with
      | some blk => tailOk prog inv (inv.getD b none₀) blk.code blk.term
      | none => false

theorem sub_holds {k k' : Know} {s : State} (hs : k.sub k' = true) (h : k.holds s) :
    k'.holds s := by
  simp only [Know.sub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hN, hR⟩, hF⟩, hL⟩ := hs
  obtain ⟨n, r, f, l⟩ := h
  exact ⟨fun x hx => n x (hN x hx), fun a ha => r a (hR a ha),
    fun a ha => f a (hF a ha), fun a ha => l a (hL a ha)⟩

theorem taken_holds {k : Know} {s : State} {c : Nat} (h : k.holds s) (hc : s.regs c ≠ 0) :
    (k.taken c).holds s := by
  obtain ⟨n, r, f, l⟩ := h
  refine ⟨?_, r, f, l⟩
  intro x hx
  simp only [Know.taken, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hc
  · exact n x hx

-- What holds at every reachable configuration.
def Good (prog : Prog) (inv : List Know) (c : Config) : Prop :=
  c.state.WF ∧ ∃ blk k, prog[c.block]? = some blk ∧ k.holds c.state ∧
    tailOk prog inv k c.rest blk.term = true

theorem block_ok {prog : Prog} {inv : List Know} {entry : Know} (hc : checkProg prog inv entry = true)
    {b : Nat} {blk : Block} (hb : prog[b]? = some blk) :
    tailOk prog inv (inv.getD b none₀) blk.code blk.term = true := by
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have hLt : b < prog.length := by
    rcases List.getElem?_eq_some_iff.mp hb with ⟨hLt, _⟩; exact hLt
  have := hc.2 b hLt
  rw [hb] at this
  exact this

theorem edge_target {prog : Prog} {inv : List Know} {k : Know} {b : Nat} {s : State}
    (he : edge prog inv k b = true) (h : k.holds s) :
    ∃ blk, prog[b]? = some blk ∧ (inv.getD b none₀).holds s := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨prog[b], List.getElem?_eq_getElem he.1, sub_holds he.2 h⟩

theorem term_target {prog : Prog} {inv : List Know} {k : Know} {s : State} {t : Term} {b : Nat}
    (ht : termOk prog inv k t = true) (h : k.holds s) (hf : follow s t = some b) :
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
      exact edge_target ht.2 h
  | ret => simp [follow] at hf

theorem reach_good {prog : Prog} {inv : List Know} {entry : Know} {e : Env} {start : State}
    (hc : checkProg prog inv entry = true) (wf : start.WF) (h : entry.holds start)
    {c : Config} (hr : Reach prog e start c) : Good prog inv c := by
  induction hr with
  | init hb =>
    have hEntry : entry.sub (inv.getD 0 none₀) = true := by
      simp only [checkProg, Bool.and_eq_true] at hc; exact hc.1.2
    exact ⟨wf, _, _, hb, sub_holds hEntry h, block_ok hc hb⟩
  | @step b x xs s t s' _ hs ih =>
    obtain ⟨wfs, blk, k, hb, hk, ht⟩ := ih
    simp only [tailOk, Know.after] at ht
    cases hn : k.next x with
    | none => rw [hn] at ht; simp at ht
    | some k' =>
      rw [hn] at ht
      obtain ⟨s'', hStep, wf', h'⟩ := step_sound e t wfs hk hn
      rw [hs] at hStep
      cases hStep
      exact ⟨wf', blk, k', hb, h', by simpa [tailOk] using ht⟩
  | @jump b s t blk b' blk' _ hb hf hb' ih =>
    obtain ⟨wfs, blk₀, k, hb₀, hk, ht⟩ := ih
    rw [hb] at hb₀
    cases hb₀
    simp only [tailOk, Know.after] at ht
    obtain ⟨_, hTarget, hInv⟩ := term_target ht hk hf
    rw [hb'] at hTarget
    cases hTarget
    exact ⟨wfs, blk', _, hb', hInv, block_ok hc hb'⟩

-- The certificate theorem for a function body.
theorem progSound {prog : Prog} {inv : List Know} {entry : Know}
    (hc : checkProg prog inv entry = true) : Faultless prog entry.holds := by
  intro e start wf h
  have hLen : 0 < prog.length := by
    simp only [checkProg, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
  refine ⟨⟨prog[0], List.getElem?_eq_getElem hLen⟩, ?_⟩
  intro c hr
  obtain ⟨wfs, blk, k, hb, hk, ht⟩ := reach_good hc wf h hr
  refine ⟨?_, ?_⟩
  · intro x xs hRest
    rw [hRest] at ht
    simp only [tailOk, Know.after] at ht
    cases hn : k.next x with
    | none => rw [hn] at ht; simp at ht
    | some k' =>
      obtain ⟨s', hStep, _, _⟩ := step_sound e c.time wfs hk hn
      rw [hStep]; rfl
  · intro hRest blk' hb' b' hf
    rw [hb] at hb'
    cases hb'
    rw [hRest] at ht
    simp only [tailOk, Know.after] at ht
    obtain ⟨blk'', hTarget, _⟩ := term_target ht hk hf
    rw [hTarget]; rfl

end GV.Heap
