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

end GV.Heap
