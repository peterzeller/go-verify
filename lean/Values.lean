import GoVerify

namespace GV.Data

-- A typed, finite command tree. Local bindings are higher-order abstract
-- syntax. The continuation receives a value of exactly the bound type.
inductive Exec : Type → Type 1 where
  | pure {α : Type} (x : α) : Exec α
  | guard {α : Type} (ok : Prop) (x : α) : Exec α
  | bind {α β : Type} (e : Exec α) (k : α → Exec β) : Exec β
  | branch {α : Type} (b : Bool) (yes no : Exec α) : Exec α

inductive Returns : {α : Type} → Exec α → α → Prop where
  | pure : Returns (.pure x) x
  | guard : ok → Returns (.guard ok x) x
  | bind : Returns e x → Returns (k x) y → Returns (.bind e k) y
  | yes : Returns a x → Returns (.branch true a b) x
  | no : Returns b x → Returns (.branch false a b) x

def wp {α : Type} (e : Exec α) (q : α → Prop) : Prop :=
  match e with
  | .pure x => q x
  | .guard ok x => ok ∧ q x
  | .bind a k => wp a (fun x => wp (k x) q)
  | .branch b yes no => (b = true → wp yes q) ∧ (b = false → wp no q)

theorem sound {α : Type} {e : Exec α} {q : α → Prop} (h : wp e q) :
    ∃ x, Returns e x ∧ q x := by
  induction e with
  | pure x => exact ⟨x, .pure, h⟩
  | guard ok x => exact ⟨x, .guard h.1, h.2⟩
  | bind a k ha hk =>
    simp only [wp] at h
    obtain ⟨x, hx, post⟩ := ha h
    obtain ⟨y, hy, done⟩ := hk x post
    exact ⟨y, .bind hx hy, done⟩
  | branch b yes no hy hn =>
    cases b
    · obtain ⟨x,hx,p⟩ := hn (h.2 rfl)
      exact ⟨x,.no hx,p⟩
    · obtain ⟨x,hx,p⟩ := hy (h.1 rfl)
      exact ⟨x,.yes hx,p⟩

-- Permissions are immutable. Updating the unique writable root returns a
-- new snapshot with the same allocation identity and ledger. Reads and
-- writes use backing locations, including offsets for subslices.
structure World where
  ledger : Ledger
  own : Shares

def World.full (w : World) (loc : Loc) :=
  0 < w.own loc ∧ w.own loc = w.ledger.capacity loc

structure Ref (α : Type) where
  id : Nat
  nil : Bool
  contents : α

def Ref.borrow (w : World) (p : Ref α) := p.nil = true ∨ 0 < w.own (p.id,0)
def Ref.writable (w : World) (p : Ref α) := p.nil = true ∨ w.full (p.id,0)

def deref (w : World) (p : Ref α) : Exec α :=
  .guard (p.nil = false ∧ 0 < w.own (p.id,0)) p.contents

def setRef (w : World) (p : Ref α) (x : α) : Exec (Ref α) :=
  .guard (p.nil = false ∧ w.full (p.id,0)) {p with contents := x}

structure Slice (α : Type) where
  backing : List α
  id : Nat
  offset : Nat
  size : Nat
  capacity : Nat
  nil : Bool
  fits : size ≤ capacity ∧ offset + capacity ≤ backing.length ∧
    capacity < 2147483648 ∧ (nil = true → capacity = 0)

def Slice.borrow (w : World) (s : Slice α) :=
  ∀ i, i < s.size → 0 < w.own (s.id, s.offset + i)

def Slice.writable (w : World) (s : Slice α) :=
  ∀ i, i < s.size → w.full (s.id, s.offset + i)

@[simp] theorem size_signed (s : Slice α) : (word s.size).toInt = ↑s.size :=
  signed_word (Nat.lt_of_le_of_lt s.fits.1 s.fits.2.2.1)

@[simp] theorem capacity_signed (s : Slice α) : (word s.capacity).toInt = ↑s.capacity :=
  signed_word s.fits.2.2.1

def read [Inhabited α] (w : World) (s : Slice α) (i : Int) : Exec α :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ 0 < w.own (s.id,s.offset + i.toNat))
    (s.backing.getD (s.offset + i.toNat) default)

def setSlice (w : World) (s : Slice α) (i : Int) (x : α) : Exec (Slice α) :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ w.full (s.id,s.offset + i.toNat))
    {s with backing := s.backing.set (s.offset + i.toNat) x, fits := by simpa using s.fits}

def subslice (s : Slice α) (lo hi : Int) : Exec (Slice α) :=
  if h : 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity then
    .pure ⟨s.backing, s.id, s.offset + lo.toNat, hi.toNat - lo.toNat,
      s.capacity - lo.toNat, s.nil, by
        obtain ⟨_,cap,bound,nil⟩ := s.fits
        exact ⟨by omega, by omega, by omega, fun e => by have := nil e; omega⟩⟩
  else .guard False s

-- A map has a single read capability. Nil maps have no entries. Keys in
-- this fragment have reflexive equality (integer, byte string or bool).
structure Dict (κ α : Type) where
  entries : List (κ × α)
  id : Nat
  nil : Bool
  empty : nil = true → entries = []

def Dict.borrow (w : World) (m : Dict κ α) := m.nil = true ∨ 0 < w.own (m.id,0)

def Dict.writable (w : World) (m : Dict κ α) := m.nil = true ∨ w.full (m.id,0)

-- The first matching entry wins. Inserting a key replaces all old bindings
-- for it and preserves every other key. We quantify over all lists, which
-- include every finite Go map with one entry per key.
def setMap [BEq κ] (w : World) (m : Dict κ α) (key : κ) (x : α) : Exec (Dict κ α) :=
  .guard (m.nil = false ∧ w.full (m.id,0))
    ⟨(key,x) :: m.entries.filter (fun p => !(p.1 == key)), m.id, false, by simp⟩

def lookup [BEq κ] (w : World) (m : Dict κ α) (key : κ) (zero : α) : Exec (α × Bool) :=
  .guard (Dict.borrow w m) (match m.entries.find? (fun p => p.1 == key) with
    | some p => (p.2, true)
    | none => (zero, false))

abbrev Bytes := List (BitVec 8)
def concat (a b : Bytes) : Exec Bytes :=
  .guard (a.length + b.length < 2147483648) (a ++ b)

def byteAt (s : Bytes) (i : Int) : Exec (BitVec 8) :=
  .guard (0 ≤ i ∧ i.toNat < s.length) (s.getD i.toNat 0)
def byteSlice (s : Bytes) (lo hi : Int) : Exec Bytes :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.length)
    ((s.take hi.toNat).drop lo.toNat)

def lift1 (f : α → β) (a : Exec α) : Exec β :=
  .bind a (fun x => .pure (f x))
def lift2 (f : α → β → γ) (a : Exec α) (b : Exec β) : Exec γ :=
  .bind a (fun x => .bind b (fun y => .pure (f x y)))
def both (a b : Exec Bool) : Exec Bool :=
  .bind a (fun x => .branch x b (.pure false))
def either (a b : Exec Bool) : Exec Bool :=
  .bind a (fun x => .branch x (.pure true) b)

structure Program (A B : Type) where
  borrow : World → A → Prop
  pre : World → A → Exec Bool
  body : World → A → Exec B
  post : World → A → B → Exec Bool

def TotalCorrect (p : Program A B) :=
  ∀ w a, Valid w.ledger w.own → p.borrow w a →
    ∃ enabled, Returns (p.pre w a) enabled ∧
      (enabled = true → ∃ r, Returns (p.body w a) r ∧
        Returns (p.post w a r) true ∧ p.borrow w a)

theorem verify (p : Program A B)
    (proof : ∀ w a, Valid w.ledger w.own → p.borrow w a →
      wp (p.pre w a) (fun b => b = true →
        wp (p.body w a) (fun r => wp (p.post w a r) (· = true)))) :
    TotalCorrect p := by
  intro w a valid access
  obtain ⟨enabled,he,h⟩ := sound (proof w a valid access)
  refine ⟨enabled,he,?_⟩
  intro pre
  obtain ⟨r, hr, post⟩ := sound (h pre)
  obtain ⟨_,hp,rfl⟩ := sound post
  exact ⟨r,hr,hp,access⟩

macro "verify_values " prog:term : tactic => `(tactic| (
  apply GV.Data.verify
  intro w args valid access
  simp [$prog:term, GV.Data.wp, GV.Data.lift1, GV.Data.lift2, GV.Data.both,
    GV.Data.either, GV.Data.read, GV.Data.lookup, GV.Data.byteAt,
    GV.Data.byteSlice, GV.Data.concat, GV.Data.Slice.borrow, GV.Data.Slice.writable,
    GV.Data.Dict.borrow, GV.Data.Dict.writable, GV.Data.Ref.borrow, GV.Data.Ref.writable,
    GV.Data.deref, GV.Data.setRef, GV.Data.setSlice, GV.Data.setMap, GV.Data.World.full] at access ⊢
  all_goals try grind
))
end GV.Data
