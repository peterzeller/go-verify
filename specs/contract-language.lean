import Memory

/-!
A prototype of the permission core proposed in `contract-language.md`.
go-verify doesn't use this file. It shows that the soundness proof still
goes through when a contract can take permissions and give others back.

Expressions, stored values and references come from `Memory.lean`.
-/

namespace GV.Proposal
open GV (Loc Expr eval safe claim)
open GV.Mem (Val Mem Ref LoopResult)

/-! ## Worlds with counted permissions -/

-- An amount for each location: 1 permits writing, any positive amount reading.
abbrev Shares := Loc → Rat

structure World where
  own : Shares
  heap : Loc → Val
  next : Nat

def World.hold (w : World) (m : Shares) : World := { w with own := m }

def World.write (w : World) (l : Loc) (v : Val) : World :=
  { w with heap := fun x => if x = l then v else w.heap x }

def World.alloc (w : World) (init : Nat → Val) : World where
  next := w.next + 1
  own l := if l.1 = w.next then 1 else w.own l
  heap l := if l.1 = w.next then init l.2 else w.heap l

def World.valid (w : World) :=
  ∀ l : Loc, 0 ≤ w.own l ∧ w.own l ≤ 1 ∧ (w.next ≤ l.1 → w.own l = 0)

/-! ## Assertions

`A w m` says that `A` holds in `w` and asks for exactly the amounts `m`.
Reads inside `A` are checked against `w.own`, the total that is held, so the
order of the parts doesn't matter. -/

abbrev Assertion := World → Shares → Prop

-- A boolean asks for nothing.
def fact (e : World → Expr Bool) : Assertion := fun w m => claim (e w) ∧ ∀ l, m l = 0

-- `&&` adds the amounts.
def both (A B : Assertion) : Assertion := fun w m =>
  ∃ a b : Shares, (∀ l, 0 ≤ a l ∧ 0 ≤ b l ∧ m l = a l + b l) ∧ A w a ∧ B w b

def implies (c : World → Expr Bool) (A : Assertion) : Assertion := fun w m =>
  safe (c w) ∧ (eval (c w) = true → A w m) ∧ (eval (c w) = false → ∀ l, m l = 0)

-- An amount `q` of everything the reference points to. Nil asks for nothing.
def access (q : Rat) (p : Ref α) : Assertion := fun _ m =>
  ∀ l, (p.region l → m l = q) ∧ (¬ p.region l → m l = 0)

/-! ## Contracts and frames -/

-- The first argument is the amount of `read`. A caller chooses it, and the
-- function has to work with any positive amount.
structure Contract (A B : Type) where
  pre : Rat → A → Assertion
  post : Rat → A → World → B → Assertion

-- What any code can do to the locations that exist when it starts: it never
-- gains a share, and it changes only locations that it held in full.
def Frame (w w' : World) :=
  w.next ≤ w'.next ∧ ∀ l : Loc, l.1 < w.next →
    w'.own l ≤ w.own l ∧ (w.own l < 1 → w'.heap l = w.heap l)

theorem Frame.refl (w : World) : Frame w w :=
  ⟨Nat.le_refl _, fun _ _ => ⟨by grind, fun _ => rfl⟩⟩

theorem Frame.trans {a b c : World} (h : Frame a b) (g : Frame b c) : Frame a c := by
  refine ⟨Nat.le_trans h.1 g.1, fun l hl => ?_⟩
  have hb := h.2 l hl
  have hc := g.2 l (Nat.lt_of_lt_of_le hl h.1)
  refine ⟨by grind, fun hw => ?_⟩
  exact (hc.2 (by grind)).trans (hb.2 hw)

-- The shares after a call: what the caller kept and what it got back.
def settle (own lent back : Shares) : Shares := fun l => own l - lent l + back l

-- `m` can be lent from `w`.
def Lends (w : World) (m : Shares) := ∀ l, 0 ≤ m l ∧ m l ≤ w.own l

abbrev Calls := (A B : Type) → Nat → World → A → Option (B × World)

-- What a callee promises when it starts with exactly the shares `m`.
def Returns (c : Contract A B) (q : Rat) (a : A) (start : World) (r : B) (w' : World)
    (back : Shares) :=
  Frame start w' ∧ w'.valid ∧ Lends w' back ∧ c.post q a start r (w'.hold back) back

def Meets (o : Calls) (id : Nat) (c : Contract A B) :=
  ∀ w q a, 0 < q → w.valid → c.pre q a w w.own →
    ∃ r w' back, o A B id w a = some (r, w') ∧ Returns c q a w r w' back

/-! ## Commands -/

inductive Cmd : Type → Type 1 where
  | reject {α} : Cmd α
  | ret {α} (e : World → Expr α) : Cmd α
  | bind {σ α} (e : World → Expr σ) (k : σ → Cmd α) : Cmd α
  | branch {α} (e : World → Expr Bool) (yes no : Cmd α) : Cmd α
  -- Run `c`, then `k`. Only `mid` is known in between.
  | seq {σ α} (c : Cmd σ) (mid : σ → World → Prop) (k : σ → Cmd α) : Cmd α
  | store {α} (l : World → Expr Loc) (v : World → Expr Val) (k : Cmd α) : Cmd α
  | alloc {α} (init : World → Nat → Val) (k : Nat → Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : World → Expr A) (k : B → Cmd α) : Cmd α
  | loop {σ α} (n : Nat) (s : σ) (test : Nat → σ → World → Expr Bool)
      (inv : Nat → σ → World → Prop) (measure : Nat → σ → World → Expr Int)
      (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : Cmd α

inductive Stack : Type → Type 1 where
  | halt {α} (post : α → World → Prop) : Stack α
  | push {α β} (resume : α → Cmd β) (rest : Stack β) : Stack α

def resume (n : Nat) (test : Nat → σ → World → Expr Bool) (inv : Nat → σ → World → Prop)
    (m : Nat → σ → World → Expr Int) (body : Nat → σ → Cmd (LoopResult σ α))
    (exit : σ → Cmd α) : LoopResult σ α → Cmd α
  | .step s => .loop (n+1) s test inv m body exit
  | .stop s => exit s
  | .returned a => .ret (fun _ => .pure a)

-- Execution. A call runs the callee with the lent shares only.
inductive Finishes (o : Calls) : {α : Type} → World → Cmd α → Stack α → Prop where
  | done : safe (e w) → post (eval (e w)) w → Finishes o w (.ret e) (.halt post)
  | pop : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.ret e) (.push k rest)
  | bind : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.bind e k) rest
  | yes : claim (e w) → Finishes o w y k → Finishes o w (.branch e y n) k
  | no : safe (e w) → eval (e w) = false → Finishes o w n k → Finishes o w (.branch e y n) k
  | seq : Finishes o w c (.push k rest) → Finishes o w (.seq c mid k) rest
  | store : safe (l w) → safe (v w) → w.own (eval (l w)) = 1 →
      Finishes o (w.write (eval (l w)) (eval (v w))) next k → Finishes o w (.store l v next) k
  | alloc : Finishes o (w.alloc (init w)) (next w.next) k → Finishes o w (.alloc init next) k
  | call {id : Nat} : safe (a w) → Lends w m → o _ _ id (w.hold m) (eval (a w)) = some (r, w') →
      Lends w' back → Finishes o (w'.hold (settle w.own m back)) (next r) k →
      Finishes o w (.call id c a next) k
  | enter : claim (t n s w) → Finishes o w (b n s) (.push (resume n t i m b exit) k) →
      Finishes o w (.loop n s t i m b exit) k
  | leave : safe (t n s w) → eval (t n s w) = false → Finishes o w (exit s) k →
      Finishes o w (.loop n s t i m b exit) k

structure Program (A B : Type) where
  spec : Contract A B
  body : World → A → Cmd B
  deps : Calls → Prop := fun _ => True

-- The meaning of a verified function. It mentions no verification conditions.
def TotalCorrect (p : Program A B) :=
  ∀ w q a o, 0 < q → w.valid → p.deps o → p.spec.pre q a w w.own →
    Finishes o w (p.body w a) (.halt fun r w' => ∃ back, Returns p.spec q a w r w' back)

/-! ## Verification conditions

There is no write region to track. Holding a location in full is enough to
store to it, and `Frame` follows from the shares. -/

def Inv (i : Prop) (m : Expr Int) := i ∧ safe m ∧ 0 ≤ eval m

def vc (o : Calls) (start : World) {α : Type} : World → Cmd α → (α → World → Prop) → Prop
  | _, .reject, _ => False
  | w, .ret e, q => safe (e w) ∧ q (eval (e w)) w
  | w, .bind e k, q => safe (e w) ∧ vc o start w (k (eval (e w))) q
  | w, .branch e y n, q => safe (e w) ∧
      (eval (e w) = true → vc o start w y q) ∧ (eval (e w) = false → vc o start w n q)
  | w, .seq c mid k, q => vc o start w c mid ∧
      ∀ s w', Frame start w' → w'.valid → mid s w' → vc o start w' (k s) q
  | w, .store l v k, q => safe (l w) ∧ safe (v w) ∧ w.own (eval (l w)) = 1 ∧
      vc o start (w.write (eval (l w)) (eval (v w))) k q
  | w, .alloc init k, q => vc o start (w.alloc (init w)) (k w.next) q
  | w, .call id c a k, q => safe (a w) ∧ Meets o id c ∧
      ∃ r m, 0 < r ∧ Lends w m ∧ c.pre r (eval (a w)) (w.hold m) m ∧
        ∀ x w' back, Returns c r (eval (a w)) (w.hold m) x w' back →
          vc o start (w'.hold (settle w.own m back)) (k x) q
  | w, .loop n s t i m b exit, q =>
      Inv (i n s w) (m n s w) ∧ ∀ j x w', Frame start w' → w'.valid →
        Inv (i j x w') (m j x w') →
        safe (t j x w') ∧
        (eval (t j x w') = true → vc o start w' (b j x) (fun result w'' => match result with
          | .step u => Inv (i (j+1) u w'') (m (j+1) u w'') ∧ eval (m (j+1) u w'') < eval (m j x w')
          | .stop u => vc o start w'' (exit u) q
          | .returned r => q r w'')) ∧
        (eval (t j x w') = false → vc o start w' (exit x) q)

/-! ## Soundness -/

theorem frame_write {w : World} {l : Loc} (v : Val) (h : w.own l = 1) : Frame w (w.write l v) := by
  refine ⟨Nat.le_refl _, fun x _ => ⟨by simp only [World.write]; grind, fun hw => ?_⟩⟩
  have : x ≠ l := by intro e; subst e; grind
  simp [World.write, this]

theorem frame_alloc {w : World} (init : Nat → Val) : Frame w (w.alloc init) := by
  refine ⟨Nat.le_succ _, fun x hx => ?_⟩
  have : x.1 ≠ w.next := Nat.ne_of_lt hx
  simp only [World.alloc, if_neg this]
  exact ⟨by grind, fun _ => trivial⟩

theorem valid_alloc {w : World} (init : Nat → Val) (h : w.valid) : (w.alloc init).valid := by
  intro l
  have := h l
  by_cases hl : l.1 = w.next
  · simp only [World.alloc, if_pos hl]; refine ⟨by grind, by grind, fun hn => by omega⟩
  · simp only [World.alloc, if_neg hl]; exact ⟨this.1, this.2.1, fun hn => this.2.2 (by omega)⟩

theorem valid_hold {w : World} {m : Shares} (h : w.valid) (hm : Lends w m) : (w.hold m).valid := by
  intro l
  have := h l; have := hm l
  exact ⟨by simp only [World.hold]; grind, by simp only [World.hold]; grind,
    fun hn => by have := (h l).2.2 hn; simp only [World.hold]; grind⟩

-- The caller keeps everything it didn't lend, and the callee can return at
-- most what it was lent plus the objects it allocated.
theorem frame_call {w w' : World} {m back : Shares} (hm : Lends w m)
    (hf : Frame (w.hold m) w') (hb : Lends w' back) :
    Frame w (w'.hold (settle w.own m back)) := by
  refine ⟨hf.1, fun l hl => ?_⟩
  have h1 := hf.2 l hl; have h2 := hm l; have h3 := hb l
  simp only [World.hold, settle] at *
  exact ⟨by grind, fun hw => h1.2 (by grind)⟩

theorem valid_call {w w' : World} {m back : Shares} (hw : w.valid) (hm : Lends w m)
    (hf : Frame (w.hold m) w') (hv : w'.valid) (hb : Lends w' back) :
    (w'.hold (settle w.own m back)).valid := by
  intro l
  have h0 := hw l; have h2 := hm l; have h3 := hb l; have h4 := hv l
  by_cases hl : l.1 < w.next
  · have h1 := (hf.2 l hl).1
    simp only [World.hold, settle] at *
    refine ⟨by grind, by grind, fun hn => ?_⟩
    exact absurd hl (Nat.not_lt_of_le (Nat.le_trans hf.1 hn))
  · have h5 := h0.2.2 (Nat.le_of_not_lt hl)
    simp only [World.hold, settle] at *
    refine ⟨by grind, by grind, fun hn => ?_⟩
    have := h4.2.2 hn; grind

theorem sound (o : Calls) (start : World) {α : Type} (c : Cmd α)
    (q : α → World → Prop) (k : Stack α) (w : World) (hF : Frame start w) (hV : w.valid)
    (next : ∀ a w', Frame start w' → w'.valid → q a w' → Finishes o w' (.ret (fun _ => .pure a)) k)
    (h : vc o start w c q) : Finishes o w c k := by
  induction c generalizing w with
  | reject => exact False.elim h
  | ret e =>
    obtain ⟨hSafe, hPost⟩ := h
    cases next _ _ hF hV hPost with
    | done _ hFinal => exact .done hSafe hFinal
    | pop _ hRest => exact .pop hSafe hRest
  | bind e f ih => exact .bind h.1 (ih _ _ _ w hF hV next h.2)
  | branch e yes no ihYes ihNo =>
    obtain ⟨hSafe, hYes, hNo⟩ := h
    cases hGuard : eval (e w) with
    | true => exact .yes ⟨hSafe, hGuard⟩ (ihYes _ _ w hF hV next (hYes hGuard))
    | false => exact .no hSafe hGuard (ihNo _ _ w hF hV next (hNo hGuard))
  | seq c mid f ihC ihF =>
    refine .seq (ihC _ _ w hF hV (fun s w' hF' hV' hMid => ?_) h.1)
    exact .pop trivial (ihF s _ _ w' hF' hV' next (h.2 s w' hF' hV' hMid))
  | store l v rest ih =>
    obtain ⟨hL, hE, hFull, hRest⟩ := h
    exact .store hL hE hFull (ih _ _ _ (hF.trans (frame_write _ hFull)) hV next hRest)
  | alloc init rest ih =>
    exact .alloc (ih w.next _ _ _ (hF.trans (frame_alloc _)) (valid_alloc _ hV) next h)
  | call id spec args f ih =>
    obtain ⟨hSafe, hMeets, r, m, hr, hm, hPre, hRest⟩ := h
    obtain ⟨x, w', back, hRun, hRet⟩ := hMeets (w.hold m) r _ hr (valid_hold hV hm) hPre
    have hF' := hF.trans (frame_call hm hRet.1 hRet.2.2.1)
    exact .call hSafe hm hRun hRet.2.2.1
      (ih x _ _ _ hF' (valid_call hV hm hRet.1 hRet.2.1 hRet.2.2.1) next (hRest x w' back hRet))
  | loop n s test inv measure body exit ihBody ihExit =>
    obtain ⟨hInitial, hStep⟩ := h
    have hTerminates : ∀ bound : Nat, ∀ j x w', Frame start w' → w'.valid →
        Inv (inv j x w') (measure j x w') → (eval (measure j x w')).toNat = bound →
        Finishes o w' (.loop j x test inv measure body exit) k := by
      intro bound
      induction bound using Nat.strongRecOn with
      | ind bound ihSmaller =>
        intro j x w' hF hV hInv hBound
        obtain ⟨hSafe, hEnter, hLeave⟩ := hStep j x w' hF hV hInv
        cases hGuard : eval (test j x w') with
        | false => exact .leave hSafe hGuard (ihExit x _ _ w' hF hV next (hLeave hGuard))
        | true =>
          refine .enter ⟨hSafe, hGuard⟩ (ihBody j x _ _ w' hF hV ?_ (hEnter hGuard))
          intro result w'' hF' hV' hResult
          refine .pop trivial ?_
          cases result with
          | step u =>
            obtain ⟨hNext, hSmaller⟩ := hResult
            have := hNext.2.2; have := hInv.2.2
            exact ihSmaller _ (by omega) (j+1) u w'' hF' hV' hNext rfl
          | stop u => exact ihExit u _ _ w'' hF' hV' next hResult
          | returned r => exact next r w'' hF' hV' hResult
    exact hTerminates _ n s w hF hV hInitial rfl

theorem total (p : Program A B)
    (h : ∀ w q a o, 0 < q → w.valid → p.deps o → p.spec.pre q a w w.own →
      vc o w w (p.body w a) (fun r w' =>
        ∃ back, Lends w' back ∧ p.spec.post q a w r (w'.hold back) back)) : TotalCorrect p := by
  intro w q a o hq hV hD hPre
  refine sound o w (p.body w a) _ _ w (Frame.refl w) hV ?_ (h w q a o hq hV hD hPre)
  intro r w' hF hV' hPost
  obtain ⟨back, hb, hp⟩ := hPost
  exact .done trivial ⟨back, hF, hV', hb, hp⟩

/-! ## Examples -/

abbrev write (p : Ref α) := access 1 p

-- Two write permissions are never for the same object.
theorem separate {w : World} (hv : w.valid) {m : Shares} (hm : Lends w m) {p q : Ref α}
    (h : both (write p) (write q) w m) (hp : p.nil = false) (hq : q.nil = false) :
    p.id ≠ q.id := by
  intro e
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have h1 := (ha (p.id, 0)).1 ⟨hp, rfl⟩
  have h2 := (hb (p.id, 0)).1 ⟨hq, e⟩
  have := hab (p.id, 0); have := hm (p.id, 0); have := hv (p.id, 0)
  grind

-- A write and a read permission aren't either.
theorem separate_read {w : World} (hv : w.valid) {m : Shares} (hm : Lends w m) {p q : Ref α}
    {r : Rat} (hr : 0 < r) (h : both (write p) (access r q) w m)
    (hp : p.nil = false) (hq : q.nil = false) : p.id ≠ q.id := by
  intro e
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have h1 := (ha (p.id, 0)).1 ⟨hp, rfl⟩
  have h2 := (hb (p.id, 0)).1 ⟨hq, e⟩
  have := hab (p.id, 0); have := hm (p.id, 0); have := hv (p.id, 0)
  grind

-- Lending less than everything keeps the value.
theorem unchanged {w w' : World} (hv : w.valid) {m : Shares} (h : Frame (w.hold m) w') {l : Loc}
    (hl : 0 < w.own l) (hm : m l < 1) : w'.heap l = w.heap l := by
  refine (h.2 l ?_).2 hm
  have := (hv l).2.2
  exact Nat.lt_of_not_le fun hn => by have := this hn; grind

def get (w : World) (p : Ref α) (i : Nat) : Expr Word :=
  .guard (p.nil = false ∧ 0 < w.own (p.at i)) (Mem.dec (w.heap (p.at i)))

/-! ### `idOrNew` from Gobra's tour

    requires write(this)
    ensures  write(res) && res != nil                                  -/

abbrev P := Ref (Word × Word)

def orNew : Contract P P where
  pre _ this := write this
  post _ _ _ res := both (write res) (fact fun _ => .pure (!res.nil))

def orNewProgram : Program P P where
  spec := orNew
  body _ this := .branch (fun _ => .pure this.nil)
    (.alloc (fun _ _ => Mem.enc (0#64 : Word)) fun n => .ret fun _ => .pure ⟨n, false⟩)
    (.ret fun _ => .pure this)

-- The shares of a new object.
def owned (n : Nat) : Shares := fun l => if l.1 = n then 1 else 0

theorem orNew_correct : TotalCorrect orNewProgram := by
  refine total _ fun w _ this o _ hv _ hPre => ?_
  refine ⟨trivial, fun hn => ⟨trivial, ?_⟩, fun hn => ⟨trivial, ?_⟩⟩
  · refine ⟨owned w.next, fun l => ?_, owned w.next, fun _ => 0, fun l => ?_, fun l => ?_,
      ⟨trivial, rfl⟩, fun _ => rfl⟩
    · have := hv l; simp only [World.alloc, owned]; split <;> grind
    · simp only [owned]; split <;> grind
    · exact ⟨fun h => if_pos h.2, fun h => if_neg fun e => h ⟨rfl, e⟩⟩
  · have hn : this.nil = false := hn
    refine ⟨w.own, fun l => ⟨(hv l).1, by grind⟩, w.own, fun _ => 0,
      fun l => by have := hv l; grind, hPre, ⟨trivial, ?_⟩, fun _ => rfl⟩
    simp [eval, hn]

-- func client() { var p *Point; q := p.idOrNew(); q.x = 5 }
def client : Program Unit Unit where
  spec := ⟨fun _ _ => fact fun _ => .pure true, fun _ _ _ _ => fact fun _ => .pure true⟩
  deps o := Meets o 0 orNew
  body _ _ := .call 0 orNew (fun _ => .pure ⟨0, true⟩) fun q =>
    .store (fun _ => .guard (q.nil = false) (q.at 0)) (fun _ => .pure (Mem.enc (5#64 : Word)))
      (.ret fun _ => .pure ())

theorem client_correct : TotalCorrect client := by
  refine total _ fun w _ _ o _ hv hd hPre => ?_
  refine ⟨trivial, hd, 1, fun _ => 0, by grind, fun l => ⟨by grind, (hv l).1⟩, ?_, ?_⟩
  · exact fun l => ⟨fun h => (nomatch h.1), fun _ => rfl⟩
  · intro x w' back ⟨hF, hV, hB, a, b, hab, ha, hb⟩
    have hn : x.nil = false := by simpa [eval] using hb.1.2
    refine ⟨hn, trivial, ?_, trivial, fun _ => 0, fun l => ?_, ⟨trivial, rfl⟩, fun _ => rfl⟩
    · have h1 := (ha (x.at 0)).1 ⟨hn, rfl⟩
      have h2 := hab (x.at 0); have h3 := hb.2 (x.at 0); have h4 := hPre.2 (x.at 0)
      simp only [World.hold, settle, eval]; grind
    · have := hB l; have := hPre.2 l
      simp only [World.write, World.hold, settle]; grind

/-! ### A permission can be given away for good

    func (n *Node) send()  requires write(n)

After the call no positive share is left, so any later read stays unproved. -/

theorem consumed {w w' : World} {m back : Shares} {p : Ref α} {l : Loc} (hv : w.valid)
    (hm : Lends w m) (hw : write p w m) (hl : p.region l) (hb : back l = 0) :
    (w'.hold (settle w.own m back)).own l = 0 := by
  have := (hw l).1 hl; have := hm l; have := hv l
  simp only [World.hold, settle]; grind

/-! ### A recursive definition

    def list(n *Node, xs seq[int]) assertion {
        if n == nil { return len(xs) == 0 }
        return write(n) && len(xs) > 0 && n.val == xs[0] && list(n.next, xs[1:])
    }                                                                     -/

inductive Node where | mk

def next (w : World) (n : Ref Node) : Ref Node := Mem.dec (w.heap (n.at 1))

inductive list : Ref Node → List Word → Assertion where
  | nil : n.nil = true → (∀ l, m l = 0) → list n [] w m
  | cons {n : Ref Node} {m a b : Shares} {w : World} : n.nil = false → (∀ l, 0 ≤ a l ∧ 0 ≤ b l ∧ m l = a l + b l) → write n w a →
      Mem.dec (w.heap (n.at 0)) = x → list (next w n) xs w b → list n (x :: xs) w m

-- A list only depends on the objects it owns, so writing to any other
-- object keeps it. The framing holds for every recursive definition.
theorem list_frame {n : Ref Node} {xs : List Word} {w w' : World} {m : Shares}
    (h : list n xs w m) (hs : ∀ l, 0 < m l → w'.heap l = w.heap l) : list n xs w' m := by
  induction h with
  | nil hn hm => exact .nil hn hm
  | @cons _ _ n m a b w hn hab ha hx _ ih =>
    have pos : ∀ i, 0 < m (n.at i) := fun i => by
      have := (ha (n.at i)).1 ⟨hn, rfl⟩; have := hab (n.at i); grind
    have e : next w' n = next w n := by simp only [next, hs _ (pos 1)]
    refine .cons hn hab ha (by rw [hs _ (pos 0)]; exact hx) ?_
    rw [e]
    exact ih fun l hl => hs l (by have := hab l; grind)

-- Pushing onto a list gives a longer list.
theorem list_push {n p : Ref Node} {xs : List Word} {w : World} {a b : Shares} {v : Word}
    (hv : w.valid) (hm : Lends w fun l => a l + b l) (nn : ∀ l, 0 ≤ a l ∧ 0 ≤ b l)
    (hp : p.nil = false) (ha : write p w a) (hl : list n xs w b) :
    list p (v :: xs) ((w.write (p.at 0) (Mem.enc v)).write (p.at 1) (Mem.enc n))
      fun l => a l + b l := by
  have off : ∀ i l, 0 < b l → l ≠ p.at i := fun i l hb e => by
    subst e
    have := (ha (p.at i)).1 ⟨hp, rfl⟩; have := hm (p.at i); have := hv (p.at i); grind
  refine .cons hp (fun l => ⟨(nn l).1, (nn l).2, rfl⟩) ha ?_ ?_
  · have : p.at 0 ≠ p.at 1 := by simp [Ref.at]
    simp [World.write, this, Mem.dec_enc]
  · have : next ((w.write (p.at 0) (Mem.enc v)).write (p.at 1) (Mem.enc n)) p = n := by
      simp [next, World.write, Mem.dec_enc]
    rw [this]
    exact list_frame hl fun l hb => by simp [World.write, off 0 l hb, off 1 l hb]

end GV.Proposal
