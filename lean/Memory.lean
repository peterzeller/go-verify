import GoVerify

/-!
The typed heap for `GV.Program`, milestone 2 of the permission plan.

Pointers, slices and maps refer to objects in a heap. Each location
`(object, slot)` holds one stored value and an exact share of the ledger.
A read needs a positive share and a write the full share. Commands thread
the current world, and a call changes the caller's world only as its
contract's frame allows.

Scalars, strings and structs held in variables stay typed Lean values.
`Mem` encodes them into the closed universe `Val` of stored values.

This module is self-contained: it reuses only the expression language,
words and ledgers of `GoVerify`. The translator moves over to it in later
steps of the milestone.
-/

namespace GV.Mem
open GV (Word Loc Ledger Shares Valid Expr eval safe claim)

/-! ## Stored values -/

inductive Val where
  | none
  | word (w : Word)
  | bool (b : Bool)
  | str (s : String)
  | ref (id : Nat) (nil : Bool)
  | slice (id offset size capacity : Nat) (nil : Bool)
  | record (fields : List Val)
  deriving Inhabited

-- Every stored Go type decodes what it encodes. Decoding anything else
-- gives some value of the type, which only a missing share could expose.
class Mem (α : Type) where
  enc : α → Val
  dec : Val → α
  dec_enc : ∀ x, dec (enc x) = x

instance : Mem Word where
  enc := .word
  dec | .word w => w | _ => 0
  dec_enc _ := rfl

instance : Mem Bool where
  enc := .bool
  dec | .bool b => b | _ => false
  dec_enc _ := rfl

instance : Mem String where
  enc := .str
  dec | .str s => s | _ => ""
  dec_enc _ := rfl

/-! ## Worlds -/

structure World where
  ledger : Ledger
  own : Shares
  heap : Loc → Val
  -- Objects with an identity at or above `next` are not allocated.
  next : Nat
  -- A runtime chooses a capacity for each element layout and requested length.
  growth : Nat → Nat → Nat

def World.full (w : World) (l : Loc) := 0 < w.own l ∧ w.own l = w.ledger.capacity l

instance (w : World) (l : Loc) : Decidable (w.full l) := by
  unfold World.full; infer_instance

-- Shares never exceed the ledger, and objects that do not exist yet have none.
def World.valid (w : World) := Valid w.ledger w.own ∧ ∀ l : Loc, w.next ≤ l.1 → w.own l = 0

-- A held location belongs to an existing object.
theorem World.held {w : World} (h : w.valid) {l : Loc} (pos : 0 < w.own l) : l.1 < w.next :=
  Nat.lt_of_not_le fun hl => Nat.lt_irrefl 0 (h.2 l hl ▸ pos)

-- Replace one stored value. Shares and identities are unchanged.
def World.write (w : World) (l : Loc) (v : Val) : World :=
  { w with heap := fun x => if x = l then v else w.heap x }

-- A fresh object with `n` slots. The allocator holds every slot of it in
-- full, so a later write needs no other permission.
def World.alloc (w : World) (init : Nat → Val) : World :=
  { w with
    next := w.next + 1
    own := fun l => if l.1 = w.next then w.ledger.capacity l else w.own l
    heap := fun l => if l.1 = w.next then init l.2 else w.heap l }

/-! ## References -/

structure Ref (α : Type) where
  id : Nat
  nil : Bool
  deriving Inhabited

instance : Mem (Ref α) where
  enc p := .ref p.id p.nil
  dec | .ref id nil => ⟨id, nil⟩ | _ => ⟨0, true⟩
  dec_enc _ := rfl

-- Slot `i` of a pointed-to struct is field `i`. A pointer to a scalar uses slot 0.
def Ref.at (p : Ref α) (i : Nat) : Loc := (p.id, i)

def load [Mem β] (w : World) (p : Ref α) (i : Nat) : Expr β :=
  .guard (p.nil = false ∧ 0 < w.own (p.at i)) (Mem.dec (w.heap (p.at i)))

def canStore (w : World) (p : Ref α) (i : Nat) : Prop :=
  p.nil = false ∧ w.full (p.at i)

instance (w : World) (p : Ref α) (i : Nat) : Decidable (canStore w p i) := by
  unfold canStore; infer_instance

structure Slice (α : Type) where
  id : Nat
  offset : Nat
  size : Nat
  capacity : Nat
  nil : Bool
  fits : size ≤ capacity ∧ capacity < wordLimit ∧ (nil = true → capacity = 0)

instance : Inhabited (Slice α) := ⟨⟨0, 0, 0, 0, true, by simp⟩⟩

def Slice.at (s : Slice α) (i : Nat) : Loc := (s.id, s.offset + i)

def index [Mem α] (w : World) (s : Slice α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ 0 < w.own (s.at i.toNat))
    (Mem.dec (w.heap (s.at i.toNat)))

def canSet (w : World) (s : Slice α) (i : Int) : Prop :=
  0 ≤ i ∧ i.toNat < s.size ∧ w.full (s.at i.toNat)

instance (w : World) (s : Slice α) (i : Int) : Decidable (canSet w s i) := by
  unfold canSet; infer_instance

/-! ## Contracts and frames -/

-- A contract reads where `reads` holds and may write only where `writes`
-- holds. Both are sets of locations of objects that exist on entry.
structure Contract (A B : Type) where
  reads : World → A → Loc → Prop
  writes : World → A → Loc → Prop
  pre : World → A → Expr Bool
  post : World → A → B → World → Expr Bool

def Contract.borrow (c : Contract A B) (w : World) (a : A) :=
  (∀ l, c.reads w a l → 0 < w.own l) ∧ (∀ l, c.writes w a l → w.full l)

-- What a call may change. The ledger and the shares of existing objects
-- come back as they were. Stored values of existing objects change only
-- in the region. New objects are unconstrained.
def Frame (region : Loc → Prop) (w w' : World) :=
  w'.ledger = w.ledger ∧ w.next ≤ w'.next ∧ w'.growth = w.growth ∧
    ∀ l : Loc, l.1 < w.next → w'.own l = w.own l ∧ (¬ region l → w'.heap l = w.heap l)

theorem Frame.refl (r : Loc → Prop) (w : World) : Frame r w w :=
  ⟨rfl, Nat.le_refl _, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Frame.trans {r : Loc → Prop} {w₁ w₂ w₃ : World}
    (h₁ : Frame r w₁ w₂) (h₂ : Frame r w₂ w₃) : Frame r w₁ w₃ := by
  obtain ⟨hL₁, hN₁, hG₁, hO₁⟩ := h₁
  obtain ⟨hL₂, hN₂, hG₂, hO₂⟩ := h₂
  refine ⟨hL₂.trans hL₁, Nat.le_trans hN₁ hN₂, hG₂.trans hG₁, fun l hl => ?_⟩
  obtain ⟨hOwn₁, hHeap₁⟩ := hO₁ l hl
  obtain ⟨hOwn₂, hHeap₂⟩ := hO₂ l (Nat.lt_of_lt_of_le hl hN₁)
  exact ⟨hOwn₂.trans hOwn₁, fun hr => (hHeap₂ hr).trans (hHeap₁ hr)⟩

-- A frame for a smaller region is a frame for a larger one.
theorem Frame.mono {r s : Loc → Prop} {w w' : World} (h : Frame r w w')
    (sub : ∀ l, r l → s l) : Frame s w w' := by
  obtain ⟨hL, hN, hG, hO⟩ := h
  exact ⟨hL, hN, hG, fun l hl => ⟨(hO l hl).1, fun hs => (hO l hl).2 (fun hr => hs (sub l hr))⟩⟩

-- Each direct call has a typed interpretation that returns a result and
-- the new world. None includes divergence, panics and failed accesses.
abbrev Calls := (A B : Type) → Nat → World → A → Option (B × World)

def Meets (o : Calls) (id : Nat) (c : Contract A B) :=
  ∀ w a, w.valid → c.borrow w a → claim (c.pre w a) →
    ∃ r w', o A B id w a = some (r, w') ∧ claim (c.post w a r w') ∧
      Frame (c.writes w a) w w' ∧ w'.valid

/-! ## Commands -/

inductive LoopResult (σ α : Type) where
  | step (state : σ)
  | stop (state : σ)
  | returned (value : α)

-- Every expression sees the current world. Only `store`, `alloc` and
-- `call` change it.
inductive Cmd : Type → Type 1 where
  | reject {α} : Cmd α
  | ret {α} (e : World → Expr α) : Cmd α
  | bind {σ α} (e : World → Expr σ) (k : σ → Cmd α) : Cmd α
  | branch {α} (e : World → Expr Bool) (yes no : Cmd α) : Cmd α
  -- Write one location. The checker asks for the full share.
  | store {α} (l : World → Expr Loc) (v : World → Expr Val) (k : Cmd α) : Cmd α
  -- Allocate a fresh object and pass its identity on.
  | alloc {α} (init : Nat → Val) (k : Nat → Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : World → Expr A) (k : B → Cmd α) : Cmd α
  | loop {σ α} (n : Nat) (s : σ) (test inv : Nat → σ → World → Expr Bool)
      (measure : Nat → σ → World → Expr Int) (body : Nat → σ → Cmd (LoopResult σ α))
      (exit : σ → Cmd α) : Cmd α

structure Program (A B : Type) where
  spec : Contract A B
  body : A → Cmd B
  deps : Calls → Prop := fun _ => True

inductive Stack : Type → Type 1 where
  | halt {α} (post : α → World → Prop) : Stack α
  | push {α β} (resume : α → Cmd β) (rest : Stack β) : Stack α

def resume (n : Nat) (test inv : Nat → σ → World → Expr Bool) (m : Nat → σ → World → Expr Int)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : LoopResult σ α → Cmd α
  | .step s => .loop (n+1) s test inv m body exit
  | .stop s => exit s
  | .returned a => .ret (fun _ => .pure a)

-- Every constructor accounts for one control step. A store needs the
-- full share at its location. A call continues in the world the
-- interpretation returns.
inductive Finishes (o : Calls) : {α : Type} → World → Cmd α → Stack α → Prop where
  | done : safe (e w) → post (eval (e w)) w → Finishes o w (.ret e) (.halt post)
  | pop : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.ret e) (.push k rest)
  | bind : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.bind e k) rest
  | yes : claim (e w) → Finishes o w y k → Finishes o w (.branch e y n) k
  | no : safe (e w) → eval (e w) = false → Finishes o w n k → Finishes o w (.branch e y n) k
  | store : safe (l w) → safe (v w) → w.full (eval (l w)) →
      Finishes o (w.write (eval (l w)) (eval (v w))) next k → Finishes o w (.store l v next) k
  | alloc : Finishes o (w.alloc init) (next w.next) k → Finishes o w (.alloc init next) k
  | call : safe (a w) → o _ _ callee w (eval (a w)) = some (r, w') → Finishes o w' (next r) k →
      Finishes o w (.call callee c a next) k
  | enter : claim (t n s w) →
      Finishes o w (b n s) (.push (resume n t i m b exit) k) →
      Finishes o w (.loop n s t i m b exit) k
  | leave : safe (t n s w) → eval (t n s w) = false → Finishes o w (exit s) k →
      Finishes o w (.loop n s t i m b exit) k

-- The semantic statement mentions no verification conditions. For every
-- valid world that lends the footprint, the precondition is safe, and when
-- it holds the body finishes, meets the postcondition and stays in its frame.
def TotalCorrect (p : Program A B) :=
  ∀ w a o, w.valid → p.spec.borrow w a → p.deps o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      Finishes o w (p.body a) (.halt (fun r w' =>
        claim (p.spec.post w a r w') ∧ Frame (p.spec.writes w a) w w' ∧ w'.valid)))

/-! ## Verification conditions -/

def Inv (i : Expr Bool) (m : Expr Int) := claim i ∧ safe m ∧ 0 ≤ eval m

-- `region` is the write region of the function being checked and `start`
-- its entry world. A store must stay in the region or in a fresh object,
-- and so must the region of a callee.
def InRegion (region : Loc → Prop) (start : World) (l : Loc) := region l ∨ start.next ≤ l.1

def vc (o : Calls) (region : Loc → Prop) (start : World) {α : Type} :
    World → Cmd α → (α → World → Prop) → Prop
  | _, .reject, _ => False
  | w, .ret e, q => safe (e w) ∧ q (eval (e w)) w
  | w, .bind e k, q => safe (e w) ∧ vc o region start w (k (eval (e w))) q
  | w, .branch e y n, q => safe (e w) ∧
      (eval (e w) = true → vc o region start w y q) ∧ (eval (e w) = false → vc o region start w n q)
  | w, .store l v k, q => safe (l w) ∧ safe (v w) ∧ w.full (eval (l w)) ∧
      InRegion region start (eval (l w)) ∧ vc o region start (w.write (eval (l w)) (eval (v w))) k q
  | w, .alloc init k, q => vc o region start (w.alloc init) (k w.next) q
  | w, .call id c a k, q => safe (a w) ∧ Meets o id c ∧ c.borrow w (eval (a w)) ∧
      claim (c.pre w (eval (a w))) ∧ (∀ l, c.writes w (eval (a w)) l → InRegion region start l) ∧
      ∀ r w', claim (c.post w (eval (a w)) r w') → Frame (c.writes w (eval (a w))) w w' →
        w'.valid → vc o region start w' (k r) q
  | w, .loop n s t i m b exit, q =>
      Inv (i n s w) (m n s w) ∧ ∀ j x w', Frame (InRegion region start) start w' → w'.valid →
        Inv (i j x w') (m j x w') →
        safe (t j x w') ∧
        (eval (t j x w') = true → vc o region start w' (b j x) (fun result w'' => match result with
          | .step u => Inv (i (j+1) u w'') (m (j+1) u w'') ∧ eval (m (j+1) u w'') < eval (m j x w')
          | .stop u => vc o region start w'' (exit u) q
          | .returned r => q r w'')) ∧
        (eval (t j x w') = false → vc o region start w' (exit x) q)

/-! ## Soundness -/

-- For an existing object the region and its extension by fresh objects agree.
theorem Frame.ofRegion {region : Loc → Prop} {start w : World}
    (h : Frame (InRegion region start) start w) : Frame region start w := by
  obtain ⟨hL, hN, hG, hO⟩ := h
  refine ⟨hL, hN, hG, fun l hl => ⟨(hO l hl).1, fun hr => (hO l hl).2 ?_⟩⟩
  intro hIn
  rcases hIn with hIn | hFresh
  · exact hr hIn
  · exact absurd hl (Nat.not_lt_of_le hFresh)

theorem Frame.toRegion {region : Loc → Prop} {start w : World}
    (h : Frame region start w) : Frame (InRegion region start) start w :=
  h.mono (fun _ hr => Or.inl hr)

theorem frame_write {region : Loc → Prop} {start w : World} {l : Loc} (v : Val)
    (h : Frame (InRegion region start) start w) (hl : InRegion region start l) :
    Frame (InRegion region start) start (w.write l v) := by
  obtain ⟨hL, hN, hG, hO⟩ := h
  refine ⟨hL, hN, hG, fun x hx => ⟨(hO x hx).1, fun hr => ?_⟩⟩
  have hNe : x ≠ l := fun hEq => hr (hEq ▸ hl)
  simp only [World.write, if_neg hNe]
  exact (hO x hx).2 hr

theorem valid_write {w : World} (l : Loc) (v : Val) (h : w.valid) : (w.write l v).valid := h

theorem frame_alloc {region : Loc → Prop} {start w : World} (init : Nat → Val)
    (h : Frame (InRegion region start) start w) :
    Frame (InRegion region start) start (w.alloc init) := by
  obtain ⟨hL, hN, hG, hO⟩ := h
  refine ⟨hL, Nat.le_succ_of_le hN, hG, fun x hx => ?_⟩
  have hNe : x.1 ≠ w.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hN)
  refine ⟨?_, fun hr => ?_⟩
  · simp only [World.alloc, if_neg hNe]; exact (hO x hx).1
  · simp only [World.alloc, if_neg hNe]; exact (hO x hx).2 hr

theorem valid_alloc {w : World} (init : Nat → Val) (h : w.valid) : (w.alloc init).valid := by
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · by_cases hEq : l.1 = w.next
    · simp only [World.alloc, if_pos hEq]; exact Nat.le_refl _
    · simp only [World.alloc, if_neg hEq]; exact h.1 l
  · have hNe : l.1 ≠ w.next := by simp only [World.alloc] at hl; omega
    simp only [World.alloc, if_neg hNe]
    exact h.2 l (by simp only [World.alloc] at hl; omega)

theorem frame_call {region callee : Loc → Prop} {start w w' : World}
    (h : Frame (InRegion region start) start w) (hc : Frame callee w w')
    (sub : ∀ l, callee l → InRegion region start l) :
    Frame (InRegion region start) start w' :=
  h.trans (hc.mono sub)

theorem sound (o : Calls) (region : Loc → Prop) (start : World) {α : Type} (c : Cmd α)
    (q : α → World → Prop) (k : Stack α) (w : World)
    (hFrame : Frame (InRegion region start) start w) (hValid : w.valid)
    (next : ∀ a w', Frame (InRegion region start) start w' → w'.valid → q a w' →
      Finishes o w' (.ret (fun _ => .pure a)) k)
    (h : vc o region start w c q) : Finishes o w c k := by
  induction c generalizing w with
  | reject => exact False.elim h
  | ret e =>
    obtain ⟨hSafe, hPost⟩ := h
    cases next _ _ hFrame hValid hPost with
    | done _ hFinal => exact .done hSafe hFinal
    | pop _ hRest => exact .pop hSafe hRest
  | bind e f ih =>
    obtain ⟨hSafe, hContinue⟩ := h
    exact .bind hSafe (ih _ _ _ w hFrame hValid next hContinue)
  | branch e yes no ihYes ihNo =>
    obtain ⟨hSafe, hYes, hNo⟩ := h
    cases hGuard : eval (e w) with
    | true => exact .yes ⟨hSafe, hGuard⟩ (ihYes _ _ w hFrame hValid next (hYes hGuard))
    | false => exact .no hSafe hGuard (ihNo _ _ w hFrame hValid next (hNo hGuard))
  | store l v rest ih =>
    obtain ⟨hSafeL, hSafeV, hFull, hIn, hContinue⟩ := h
    have hFrame' := frame_write (eval (v w)) hFrame hIn
    exact .store hSafeL hSafeV hFull
      (ih _ _ _ hFrame' (valid_write _ _ hValid) next hContinue)
  | alloc init rest ih =>
    exact .alloc (ih w.next _ _ _ (frame_alloc init hFrame) (valid_alloc init hValid) next h)
  | call id spec args f ih =>
    obtain ⟨hSafe, hMeets, hBorrow, hPre, hSub, hContinue⟩ := h
    obtain ⟨result, w', hReturned, hPost, hCallee, hValid'⟩ := hMeets w _ hValid hBorrow hPre
    have hFrame' := frame_call hFrame hCallee hSub
    exact .call hSafe hReturned
      (ih result _ _ w' hFrame' hValid' next (hContinue result w' hPost hCallee hValid'))
  | loop n s test inv measure body exit ihBody ihExit =>
    obtain ⟨hInitial, hStep⟩ := h
    have hTerminates : ∀ bound : Nat, ∀ j x w', Frame (InRegion region start) start w' →
        w'.valid → Inv (inv j x w') (measure j x w') →
        (eval (measure j x w')).toNat = bound →
        Finishes o w' (.loop j x test inv measure body exit) k := by
      intro bound
      induction bound using Nat.strongRecOn with
      | ind bound ihSmaller =>
        intro j x w' hF hV hInv hBound
        obtain ⟨hSafe, hEnter, hLeave⟩ := hStep j x w' hF hV hInv
        cases hGuard : eval (test j x w') with
        | false =>
          exact .leave hSafe hGuard (ihExit x _ _ w' hF hV next (hLeave hGuard))
        | true =>
          let resumeLoop := resume j test inv measure body exit
          have hBody : Finishes o w' (body j x) (.push resumeLoop k) := by
            refine ihBody j x _ _ w' hF hV ?_ (hEnter hGuard)
            intro result w'' hF' hV' hResult
            have hRest : Finishes o w'' (resumeLoop result) k := by
              cases result with
              | step u =>
                obtain ⟨hNext, hSmaller⟩ := hResult
                have hNonneg := hInv.2.2
                have hLess : (eval (measure (j+1) u w'')).toNat < bound := by
                  have := hNext.2.2; omega
                exact ihSmaller _ hLess (j+1) u w'' hF' hV' hNext rfl
              | stop u => exact ihExit u _ _ w'' hF' hV' next hResult
              | returned r => exact next r w'' hF' hV' hResult
            exact .pop trivial hRest
          exact .enter ⟨hSafe, hGuard⟩ hBody
    exact hTerminates _ n s w hFrame hValid hInitial rfl

-- The driver proves this premise. TotalCorrect itself never mentions vc.
theorem total (p : Program A B)
    (h : ∀ w a o, w.valid → p.spec.borrow w a → p.deps o →
      safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
        vc o (p.spec.writes w a) w w (p.body a) (fun r w' => claim (p.spec.post w a r w')))) :
    TotalCorrect p := by
  intro w a o hValid hBorrow hDeps
  obtain ⟨hSafe, hBody⟩ := h w a o hValid hBorrow hDeps
  refine ⟨hSafe, fun hPre => ?_⟩
  refine sound o (p.spec.writes w a) w (p.body a) _ _ w (Frame.refl _ w) hValid ?_ (hBody hPre)
  intro r w' hF hV hPost
  exact .done trivial ⟨hPost, hF.ofRegion, hV⟩

end GV.Mem
