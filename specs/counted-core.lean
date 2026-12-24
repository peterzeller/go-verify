import GoVerify

/-!
The typed heap model. Every go-verify result is a theorem
`GV.Mem.TotalCorrect program` about a `GV.Mem.Program`.

Pointers, slices and maps refer to objects in a heap. Each location
`(object, slot)` holds one stored value and an exact share of the ledger.
A read needs a positive share and a write the full share. Commands thread
the current world, and a call changes the caller's world only as its
contract's frame allows.

Scalars, strings and structs held in variables stay typed Lean values.
`Mem` encodes them into the closed universe `Val` of stored values.

This module reuses only the expression language, words and ledgers of
`GoVerify`. Its sections define the world, references, slices and maps,
commands and their execution, contracts and frames, the verification
conditions with their soundness theorem `total`, and the proof automation
`go_mem_quick`, which uses only directed steps.
-/

namespace GV.Mem
open GV (Word Loc Expr eval safe claim)

/-! ## Stored values -/

-- One case per kind of Go value the translator stores: integers of each
-- width, booleans, byte strings, floats, structs as nested pairs, and the
-- descriptors of pointers, slices and maps. A map's entries live in slot 0
-- of its object.
inductive Val where
  | none
  | unit
  | bits (n : Nat) (v : BitVec n)
  | bool (b : Bool)
  | bytes (b : List (BitVec 8))
  | float (f : Float)
  | float32 (f : Float32)
  | pair (a b : Val)
  | ref (id : Nat) (nil : Bool)
  | slice (id offset size capacity : Nat) (nil : Bool)
  | dict (id : Nat) (nil : Bool)
  | entries (kv : List (Val × Val))
  deriving Inhabited

-- Every stored Go type decodes what it encodes. Decoding anything else
-- gives some value of the type, which only a missing share could expose.
class Mem (α : Type) where
  enc : α → Val
  dec : Val → α
  dec_enc : ∀ x, dec (enc x) = x

instance : Mem (BitVec n) where
  enc := .bits n
  dec | .bits m v => if h : m = n then h ▸ v else 0 | _ => 0
  dec_enc _ := by simp

instance : Mem Bool where
  enc := .bool
  dec | .bool b => b | _ => false
  dec_enc _ := rfl

instance : Mem (List (BitVec 8)) where
  enc := .bytes
  dec | .bytes b => b | _ => []
  dec_enc _ := rfl

instance : Mem Float where
  enc := .float
  dec | .float f => f | _ => 0
  dec_enc _ := rfl

instance : Mem Float32 where
  enc := .float32
  dec | .float32 f => f | _ => 0
  dec_enc _ := rfl

instance : Mem Unit where
  enc _ := .unit
  dec _ := ()
  dec_enc _ := rfl

instance [Mem α] [Mem β] : Mem (α × β) where
  enc x := .pair (Mem.enc x.1) (Mem.enc x.2)
  dec | .pair a b => (Mem.dec a, Mem.dec b) | _ => (Mem.dec .none, Mem.dec .none)
  dec_enc x := by simp [Mem.dec_enc]

/-! ## Worlds -/

-- An amount for each location: 1 permits writing, any positive amount reading.
abbrev Shares := Loc → Rat

structure World where
  own : Shares
  heap : Loc → Val
  -- Objects with an identity at or above `next` are not allocated.
  next : Nat
  -- A runtime chooses a capacity for each element layout and requested length.
  growth : Nat → Nat → Nat

def World.full (w : World) (l : Loc) := w.own l = 1

instance (w : World) (l : Loc) : Decidable (w.full l) := by
  unfold World.full; infer_instance

theorem World.full_pos {w : World} {l : Loc} (h : w.full l) : 0 < w.own l := by
  unfold World.full at h; grind

-- Nobody holds more than one full share, and objects that do not exist yet
-- have none.
def World.valid (w : World) :=
  ∀ l : Loc, 0 ≤ w.own l ∧ w.own l ≤ 1 ∧ (w.next ≤ l.1 → w.own l = 0)

-- A held location belongs to an existing object.
theorem World.held {w : World} (h : w.valid) {l : Loc} (pos : 0 < w.own l) : l.1 < w.next :=
  Nat.lt_of_not_le fun hl => by have := (h l).2.2 hl; grind

-- The same memory with other shares, such as those that a call lends.
def World.hold (w : World) (m : Shares) : World := { w with own := m }

-- The memory alone. Which locations a contract names depends on stored
-- values but not on who holds a share.
def World.seen (w : World) : World := w.hold fun _ => 1

-- Replace one stored value. Shares and identities are unchanged.
def World.write (w : World) (l : Loc) (v : Val) : World :=
  { w with heap := fun x => if x = l then v else w.heap x }

-- A fresh object. The allocator holds every slot of it in full.
def World.alloc (w : World) (init : Nat → Val) : World :=
  { w with
    next := w.next + 1
    own := fun l => if l.1 = w.next then 1 else w.own l
    heap := fun l => if l.1 = w.next then init l.2 else w.heap l }

/-! ## References -/

structure Ref (α : Type) where
  id : Nat
  nil : Bool

-- The Go zero value of a pointer is nil.
instance : Inhabited (Ref α) := ⟨⟨0, true⟩⟩

instance : Mem (Ref α) where
  enc p := .ref p.id p.nil
  dec | .ref id nil => ⟨id, nil⟩ | _ => ⟨0, true⟩
  dec_enc _ := rfl

-- Slot `i` of a pointed-to struct is field `i`. A pointer to a scalar uses slot 0.
def Ref.at (p : Ref α) (i : Nat) : Loc := (p.id, i)

-- The pointer to a new object. Its slots hold the encoded fields.
def Ref.new (α : Type) (id : Nat) : Ref α := ⟨id, false⟩

def cells (init : List Val) : World → Nat → Val := fun _ i => init.getD i .none

-- Pointer comparison. Two nil pointers are equal whatever they name.
def Ref.same (p q : Ref α) : Bool :=
  (p.nil && q.nil) || (!p.nil && !q.nil && p.id == q.id)

def load [Mem β] (w : World) (p : Ref α) (i : Nat) : Expr β :=
  .guard (p.nil = false ∧ 0 < w.own (p.at i)) (Mem.dec (w.heap (p.at i)))

def canStore (w : World) (p : Ref α) (i : Nat) : Prop :=
  p.nil = false ∧ w.full (p.at i)

instance (w : World) (p : Ref α) (i : Nat) : Decidable (canStore w p i) := by
  unfold canStore; infer_instance

-- The location of slot `i` of a non-nil pointer. The store checks the share.
def Ref.slot (p : Ref α) (i : Nat) : Expr Loc := .guard (p.nil = false) (p.at i)

-- A Go struct is a chain of pairs ending in `Unit`. A pointed-to struct
-- keeps field `i` in slot `i`.
class Fields (α : Type) where
  arity : Nat
  gather : (Nat → Val) → α

instance : Fields Unit := ⟨0, fun _ => ()⟩

instance [Mem α] [Fields β] : Fields (α × β) :=
  ⟨Fields.arity β + 1, fun h => (Mem.dec (h 0), Fields.gather (fun i => h (i + 1)))⟩

@[simp] theorem Fields.arity_unit : Fields.arity Unit = 0 := rfl
@[simp] theorem Fields.arity_prod [Mem α] [Fields β] :
    Fields.arity (α × β) = Fields.arity β + 1 := rfl
@[simp] theorem Fields.gather_unit (h : Nat → Val) : (Fields.gather h : Unit) = () := rfl
@[simp] theorem Fields.gather_prod [Mem α] [Fields β] (h : Nat → Val) :
    (Fields.gather h : α × β) = (Mem.dec (h 0), Fields.gather (fun i => h (i + 1))) := rfl

-- Loading a whole struct reads every field and needs a share of each.
def loadAll (β : Type) [Fields β] (w : World) (p : Ref α) : Expr β :=
  .guard (p.nil = false ∧ ∀ i, i < Fields.arity β → 0 < w.own (p.at i))
    (Fields.gather (fun i => w.heap (p.at i)))

-- The value stored in slot `i`, as contracts name the resources below a
-- pointer. Loads check the share; this only reads.
def Ref.get (β : Type) [Mem β] (w : World) (p : Ref α) (i : Nat) : β := Mem.dec (w.heap (p.at i))

-- A load with its stored type named, as the printer writes it.
def loadField (β : Type) [Mem β] (w : World) (p : Ref α) (i : Nat) : Expr β := load w p i

structure Slice (α : Type) where
  id : Nat
  offset : Nat
  size : Nat
  capacity : Nat
  nil : Bool
  fits : size ≤ capacity ∧ capacity < wordLimit ∧ (nil = true → capacity = 0)

instance : Inhabited (Slice α) := ⟨⟨0, 0, 0, 0, true, by simp⟩⟩

def Slice.at (s : Slice α) (i : Nat) : Loc := (s.id, s.offset + i)

instance : Mem (Slice α) where
  enc s := .slice s.id s.offset s.size s.capacity s.nil
  dec
    | .slice id offset size capacity nil =>
      if h : size ≤ capacity ∧ capacity < wordLimit ∧ (nil = true → capacity = 0)
      then ⟨id, offset, size, capacity, nil, h⟩ else default
    | _ => default
  dec_enc s := by
    cases s with
    | mk id offset size capacity nil fits => exact (dif_pos fits).trans rfl

-- A map is one object. Its entries are stored in slot 0, so reading needs
-- a positive share there and updating needs the full share.
structure Dict (κ α : Type) where
  id : Nat
  nil : Bool

-- The Go zero value of a map is nil.
instance : Inhabited (Dict κ α) := ⟨⟨0, true⟩⟩

instance : Mem (Dict κ α) where
  enc m := .dict m.id m.nil
  dec | .dict id nil => ⟨id, nil⟩ | _ => ⟨0, true⟩
  dec_enc _ := rfl

def Dict.at (m : Dict κ α) : Loc := (m.id, 0)

-- The entries a map holds in a world. A nil map has none.
def Dict.entries [Mem κ] [Mem α] (w : World) (m : Dict κ α) : List (κ × α) :=
  if m.nil then [] else match w.heap m.at with
    | .entries kv => kv.map fun p => (Mem.dec p.1, Mem.dec p.2)
    | _ => []

def Dict.region (m : Dict κ α) (l : Loc) : Prop := m.nil = false ∧ l = m.at

-- Map length observes the same slot as lookup, including after a store.
def Dict.length [Mem κ] [Mem α] (w : World) (m : Dict κ α) : Expr Word :=
  .guard (m.nil = true ∨ 0 < w.own m.at) (GV.word (m.entries w).length)

-- The first matching entry wins. A nil map reads as empty without a share.
def lookup [Mem κ] [Mem α] [BEq κ] (w : World) (m : Dict κ α) (key : κ) (zero : α) : Expr (α × Bool) :=
  .guard (m.nil = true ∨ 0 < w.own m.at) (match (m.entries w).find? (fun p => p.1 == key) with
    | some p => (p.2, true)
    | none => (zero, false))

-- The stored entries after an update, which replaces all old bindings for the key.
def Dict.update [Mem κ] [Mem α] [BEq κ] (w : World) (m : Dict κ α) (key : κ) (x : α) : Val :=
  .entries ((Mem.enc key, Mem.enc x) ::
    ((m.entries w).filter (fun p => !(p.1 == key))).map fun p => (Mem.enc p.1, Mem.enc p.2))

-- Storing into a nil map panics, so the slot exists only for a non-nil map.
def Dict.slot (m : Dict κ α) : Expr Loc := .guard (m.nil = false) m.at

-- The entries after a store, read back in the written world.
@[simp] theorem Dict.entries_update [Mem κ] [Mem α] [BEq κ] {w : World} {m : Dict κ α}
    {key : κ} {x : α} (h : m.nil = false) :
    m.entries (w.write m.at (m.update w key x)) =
      (key, x) :: (m.entries w).filter (fun p => !(p.1 == key)) := by
  simp only [Dict.entries, Dict.update, World.write, h, if_true, Bool.false_eq_true, if_false,
    List.map_cons, Mem.dec_enc, List.map_map]
  have hId : ((fun p => (Mem.dec p.1, Mem.dec p.2)) ∘ fun p : κ × α => (Mem.enc p.1, Mem.enc p.2)) = _root_.id := by
    funext p; simp only [Function.comp_apply, Mem.dec_enc, _root_.id]
  rw [hId, List.map_id]

def read [Mem α] (w : World) (s : Slice α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < s.size ∧ 0 < w.own (s.at i.toNat))
    (Mem.dec (w.heap (s.at i.toNat)))

-- Conversion copies the visible bytes verbatim, including zero and invalid
-- UTF-8. Later writes cannot affect the string. Each read needs a share.
def byteString (w : World) (s : Slice (BitVec 8)) : Expr GV.Bytes :=
  .guard (∀ i, i < s.size → 0 < w.own (s.at i))
    (List.ofFn fun i : Fin s.size => Mem.dec (w.heap (s.at i.val)))

@[simp] theorem size_signed (s : Slice α) : (GV.word s.size).toInt = ↑s.size :=
  GV.signed_word (Nat.lt_of_le_of_lt s.fits.1 s.fits.2.1)

@[simp] theorem capacity_signed (s : Slice α) : (GV.word s.capacity).toInt = ↑s.capacity :=
  GV.signed_word s.fits.2.1

-- A view shares its backing object. Forming one checks its bounds only.
def subslice (s : Slice α) (lo hi : Int) : Expr (Slice α) :=
  if h : 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity then
    .pure ⟨s.id, s.offset + lo.toNat, hi.toNat - lo.toNat, s.capacity - lo.toNat, s.nil, by
      obtain ⟨_, hLimit, hNil⟩ := s.fits
      refine ⟨by omega, by omega, fun hn => ?_⟩
      simp [hNil hn]⟩
  else .guard False s

def checkRegion (s : Slice α) (lo hi : Int) : Expr Bool :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity) true

-- The backing of `make`: every slot holds the zero value.
def zeros (α : Type) [Mem α] (z : α) : World → Nat → Val := fun _ _ => Mem.enc z

-- The descriptor of a fresh backing object. `make` checks the sizes and
-- the allocation budget.
def freshSlice (α : Type) (id limit : Nat) (n c : Int) : Expr (Slice α) :=
  if h : 0 ≤ n ∧ n ≤ c ∧ c.toNat ≤ limit ∧ c.toNat < wordLimit then
    .pure ⟨id, 0, n.toNat, c.toNat, false, by refine ⟨?_, h.2.2.2, fun h => nomatch h⟩; omega⟩
  else .guard False default

-- Element and index quantification traverse the visible positions.
def elements [Mem α] (w : World) (all : Bool) (s : Slice α) (n : Int)
    (body : α → Expr Bool) : Expr Bool :=
  .bind (.guard (0 ≤ n ∧ n.toNat ≤ s.size ∧ ∀ i, i < n.toNat → 0 < w.own (s.at i)) ()) fun _ =>
    .bounded all n.toNat (fun i => body (Mem.dec (w.heap (s.at i))))

-- The visible elements as a sequence. Later writes cannot affect it.
def Slice.contents [Mem α] (w : World) (s : Slice α) : List α :=
  List.ofFn fun i : Fin s.size => Mem.dec (w.heap (s.at i.val))

def contents [Mem α] (w : World) (s : Slice α) : Expr (List α) :=
  .guard (∀ i, i < s.size → 0 < w.own (s.at i)) (s.contents w)

@[simp, grind =] theorem Slice.length_contents [Mem α] {w : World} {s : Slice α} :
    (s.contents w).length = s.size := by simp [Slice.contents]

@[simp, grind =] theorem Slice.getElem?_contents [Mem α] {w : World} {s : Slice α} {i : Nat} :
    (s.contents w)[i]? = if i < s.size then some (Mem.dec (w.heap (s.at i))) else none := by
  by_cases h : i < s.size <;> simp [Slice.contents, h]

@[simp, grind =] theorem Slice.getElem_contents [Mem α] {w : World} {s : Slice α} {i : Nat}
    {h : i < (s.contents w).length} : (s.contents w)[i] = Mem.dec (w.heap (s.at i)) := by
  simp [Slice.contents]

-- Equal contents are equal lengths and elements.
theorem Slice.contents_eq [Mem α] {w : World} {s : Slice α} {l : List α} :
    s.contents w = l ↔ s.size = l.length ∧
      ∀ i, i < s.size → l[i]? = some (Mem.dec (w.heap (s.at i))) := by
  constructor
  · rintro rfl
    simp +contextual
  · rintro ⟨size, elements⟩
    apply List.ext_getElem?
    intro i
    by_cases h : i < s.size
    · rw [elements i h]; simp [h]
    · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]

theorem Slice.eq_contents [Mem α] {w : World} {s : Slice α} {l : List α} :
    l = s.contents w ↔ s.size = l.length ∧
      ∀ i, i < s.size → l[i]? = some (Mem.dec (w.heap (s.at i))) := by
  rw [eq_comm, contents_eq]

theorem Slice.nth_contents [Mem α] {w : World} {s : Slice α} {i : Nat} {x : α} :
    (s.contents w)[i]? = some x ↔ i < s.size ∧ Mem.dec (w.heap (s.at i)) = x := by
  simp

theorem Slice.mem_contents [Mem α] {w : World} {s : Slice α} {x : α} :
    x ∈ s.contents w ↔ ∃ i, i < s.size ∧ Mem.dec (w.heap (s.at i)) = x := by
  simp [List.mem_iff_getElem]

-- Two slices that are the same value: address, length and capacity.
def Slice.same (s t : Slice α) : Bool :=
  s.nil == t.nil && (s.nil || (s.id == t.id && s.offset == t.offset)) &&
    s.size == t.size && s.capacity == t.capacity

-- The entries of a map as a value. The first entry for a key counts.
def Dict.value [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] (w : World) (m : Dict κ α) : GV.DictOf κ α where
  get k := ((m.entries w).find? (fun p => p.1 == k)).map Prod.snd
  finite := by
    refine ⟨(m.entries w).map Prod.fst, fun k hk => ?_⟩
    cases h : (m.entries w).find? (fun p => p.1 == k) with
    | none => simp [h] at hk
    | some p =>
      have same : p.1 = k := by simpa using List.find?_some h
      exact same ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h)

theorem Slice.getD_contents [Mem α] {w : World} {s : Slice α} {i : Nat} {x : α} (h : i < s.size) :
    (s.contents w).getD i x = Mem.dec (w.heap (s.at i)) := by
  simp [List.getD, h]

theorem Slice.some_getD_contents [Mem α] {w : World} {s : Slice α} {x z : α} :
    (∃ i, i < s.size ∧ (s.contents w).getD i z = x) ↔
      ∃ i, i < s.size ∧ Mem.dec (w.heap (s.at i)) = x :=
  exists_congr fun _ => and_congr_right fun h => by rw [Slice.getD_contents h]

theorem Dict.get_value [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] {w : World} {m : Dict κ α} {k : κ} :
    (m.value w).get k = ((m.entries w).find? (fun p => p.1 == k)).map Prod.snd := rfl

theorem Dict.value_update [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] {w : World} {m : Dict κ α}
    {key : κ} {x : α} (h : m.nil = false) :
    m.value (w.write m.at (m.update w key x)) = (m.value w).update key x := by
  apply GV.DictOf.same
  intro k
  rw [GV.DictOf.get_update, get_value, get_value, entries_update h, List.find?_cons, List.find?_filter]
  by_cases e : k = key
  · simp [e]
  · have : (key == k) = false := by simpa using Ne.symm e
    simp only [this, e, if_false]
    congr 2
    funext p
    by_cases h : p.1 = k <;> simp_all

def dictContents [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] (w : World) (m : Dict κ α) :
    Expr (GV.DictOf κ α) :=
  .guard (m.nil = true ∨ 0 < w.own m.at) (m.value w)

-- Rules for proving the generated contract expressions. Keep the
-- definedness of the guard even when an implication is vacuous.
theorem claimBind {α : Type} (x : Expr α) (f : α → Expr Bool) :
    claim (.bind x f) ↔ safe x ∧ claim (f (eval x)) := by
  simp only [claim, safe, eval, and_assoc]

theorem claimBindPure (a : α) (f : α → Expr Bool) : claim (.bind (.pure a) f) ↔ claim (f a) := by
  simp [claimBind, safe, eval]

theorem claimBindBoth {e : Expr α} {f p q : α → Expr Bool}
    (h : ∀ x, claim (f x) ↔ claim (p x) ∧ claim (q x)) :
    claim (.bind e f) ↔ claim (.bind e p) ∧ claim (.bind e q) := by
  simp only [claimBind, h]
  grind

theorem claimImpl (p q : Expr Bool) :
    claim (GV.either (.bind p (fun b => .pure (!b))) q) ↔
      safe p ∧ (eval p = true → claim q) := by
  cases h : eval p <;> simp [claim, GV.safe_either, GV.eval_either, safe, eval, h, and_assoc]

theorem claimIndices (n : Int) (f : Word → Expr Bool) :
    claim (indices true n f) ↔ ∀ i, i < n.toNat → claim (f (word i)) := by
  simp only [indices, claim, safe, eval, if_true, decide_eq_true_eq]
  grind

theorem claimNaturals (n : Int) (f : Int → Expr Bool) :
    claim (naturals true n f) ↔ ∀ i : Nat, i < n.toNat → claim (f ↑i) := by
  simp only [naturals, claim, safe, eval, if_true, decide_eq_true_eq]
  grind

theorem claimPure (b : Bool) : claim (.pure b) ↔ b = true := by simp [claim, safe, eval]

/-! ## Regions of contracts -/

-- The locations a borrow names. A nil reference names none.
def Ref.region (p : Ref α) (l : Loc) : Prop := p.nil = false ∧ l.1 = p.id

def Slice.region (s : Slice α) (lo hi : Int) (l : Loc) : Prop :=
  s.nil = false ∧ l.1 = s.id ∧ s.offset + lo.toNat ≤ l.2 ∧ l.2 < s.offset + hi.toNat

-- The location of a visible element. Forming it checks the bounds; the
-- store checks the share.
def element (s : Slice α) (i : Int) : Expr Loc :=
  .guard (0 ≤ i ∧ i.toNat < s.size) (s.at i.toNat)

def canSet (w : World) (s : Slice α) (i : Int) : Prop :=
  0 ≤ i ∧ i.toNat < s.size ∧ w.full (s.at i.toNat)

instance (w : World) (s : Slice α) (i : Int) : Decidable (canSet w s i) := by
  unfold canSet; infer_instance

/-! ## Permissions

An assertion of a contract asks for access to locations. `&&` adds two
requests up: a location that one side wants to write can't appear in the
other. `apart` states this, so no amounts are needed. -/

structure Access where
  reads : Loc → Prop
  writes : Loc → Prop
  apart : Prop

namespace Access

def none : Access := ⟨fun _ => False, fun _ => False, True⟩
def read (r : Loc → Prop) : Access := ⟨r, fun _ => False, True⟩
def write (r : Loc → Prop) : Access := ⟨fun _ => False, r, True⟩

def any (a : Access) (l : Loc) : Prop := a.reads l ∨ a.writes l

-- No location that one side writes is used by the other.
def Apart (a b : Access) : Prop :=
  ∀ l, (a.writes l → ¬ b.any l) ∧ (b.writes l → ¬ a.any l)

def both (a b : Access) : Access where
  reads l := a.reads l ∨ b.reads l
  writes l := a.writes l ∨ b.writes l
  apart := a.apart ∧ b.apart ∧ a.Apart b

def when (c : Prop) (a : Access) : Access where
  reads l := c ∧ a.reads l
  writes l := c ∧ a.writes l
  apart := c → a.apart

-- One request for each `i` with `p i`.
def each {ι : Type} (p : ι → Prop) (a : ι → Access) : Access where
  reads l := ∃ i, p i ∧ (a i).reads l
  writes l := ∃ i, p i ∧ (a i).writes l
  apart := (∀ i, p i → (a i).apart) ∧ ∀ i j, p i → p j → i ≠ j → (a i).Apart (a j)

-- `m` is exactly what `a` asks for when a read gets the amount `q`.
def Is (a : Access) (q m : Shares) : Prop :=
  a.apart ∧ ∀ l, (a.writes l → m l = 1) ∧ (¬ a.writes l → a.reads l → m l = q l) ∧
    (¬ a.writes l → ¬ a.reads l → m l = 0)

-- `w` has what `a` asks for.
def Held (a : Access) (q : Shares) (w : World) : Prop :=
  a.apart ∧ (∀ l, a.writes l → w.full l) ∧ ∀ l, a.reads l → q l ≤ w.own l

-- Enough to lend `a`: a caller keeps a part of each share that it lends for
-- reading, so any positive share will do.
def Lent (a : Access) (w : World) : Prop :=
  a.apart ∧ (∀ l, a.writes l → w.full l) ∧ ∀ l, a.reads l → 0 < w.own l

-- Shares that permit all accesses of `a`.
def Permits (a : Access) (m : Shares) : Prop := ∀ l, a.any l → 0 < m l

end Access

/-! ## Contracts and frames -/

-- `keeps` comes from `borrows` and is asked for on entry and on exit. A call
-- takes `takes` for good and hands `gives` to its caller.
structure Contract (A B : Type) where
  keeps : World → A → Access := fun _ _ => .none
  takes : World → A → Access := fun _ _ => .none
  gives : World → A → B → World → Access := fun _ _ _ _ => .none
  pre : World → A → Expr Bool
  post : World → A → B → World → Expr Bool

def Contract.needs (c : Contract A B) (w : World) (a : A) : Access :=
  (c.keeps w.seen a).both (c.takes w.seen a)
def Contract.returns (c : Contract A B) (w : World) (a : A) (r : B) (w' : World) : Access :=
  (c.keeps w'.seen a).both (c.gives w.seen a r w'.seen)

-- Locations whose share may differ although `a` was borrowed: `b` is what
-- the borrow names afterwards.
def Access.Lost (a b : Access) (l : Loc) : Prop :=
  (a.writes l ∧ ¬ b.writes l) ∨ (a.reads l ∧ ¬ b.reads l)

-- Where a caller's share may differ after a call.
def Contract.moved (c : Contract A B) (w : World) (a : A) (w' : World) (l : Loc) : Prop :=
  (c.takes w.seen a).any l ∨ (c.keeps w.seen a).Lost (c.keeps w'.seen a) l

-- The amount of a read. A function works with any amount below a full share.
def Part (q : Shares) := ∀ l, 0 < q l ∧ q l < 1

-- What any code can do to the locations that exist when it starts: it never
-- gains a share, and it changes only locations that it held in full.
def Evolves (w w' : World) :=
  w.next ≤ w'.next ∧ w'.growth = w.growth ∧ ∀ l : Loc, l.1 < w.next →
    w'.own l ≤ w.own l ∧ (w.own l < 1 → w'.heap l = w.heap l)

theorem Evolves.refl (w : World) : Evolves w w :=
  ⟨Nat.le_refl _, rfl, fun _ _ => ⟨by grind, fun _ => rfl⟩⟩

theorem Evolves.trans {a b c : World} (h : Evolves a b) (g : Evolves b c) : Evolves a c := by
  refine ⟨Nat.le_trans h.1 g.1, g.2.1.trans h.2.1, fun l hl => ?_⟩
  have hb := h.2.2 l hl
  have hc := g.2.2 l (Nat.lt_of_lt_of_le hl h.1)
  refine ⟨by grind, fun hw => ?_⟩
  exact (hc.2 (by grind)).trans (hb.2 hw)

-- `m` can be lent from `w`.
def Lends (w : World) (m : Shares) := ∀ l, 0 ≤ m l ∧ m l ≤ w.own l

-- The shares after a call: what the caller kept and what it got back.
def settle (own lent back : Shares) : Shares := fun l => own l - lent l + back l

-- Each direct call has a typed interpretation that returns a result and
-- the new world. None includes divergence, panics and failed accesses.
abbrev Calls := (A B : Type) → Nat → World → A → Option (B × World)

-- What a function that started in `w` promises when it returns `r` in `w'`.
def Returns (c : Contract A B) (q : Shares) (w : World) (a : A) (r : B) (w' : World)
    (back : Shares) :=
  Evolves w w' ∧ w'.valid ∧ Lends w' back ∧ (c.returns w a r w').Is q back ∧
    claim (c.post w a r (w'.hold back))

def Meets (o : Calls) (id : Nat) (c : Contract A B) :=
  ∀ w q a, Part q → w.valid → (c.needs w a).Is q w.own → claim (c.pre w a) →
    ∃ r w' back, o A B id w a = some (r, w') ∧ Returns c q w a r w' back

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
  | alloc {α} (init : World → Nat → Val) (k : Nat → Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : World → Expr A) (k : B → Cmd α) : Cmd α
  -- `holds` are the permissions of the invariant besides the borrowed ones.
  | loop {σ α} (n : Nat) (s : σ) (test inv : Nat → σ → World → Expr Bool)
      (holds : Nat → σ → World → Access)
      (measure : Nat → σ → World → Expr Int) (body : Nat → σ → Cmd (LoopResult σ α))
      (exit : σ → Cmd α) : Cmd α

-- Run `body`, which continues with `rest` at the end of each of its paths.
-- The code after a branch then appears once in a program.
def Cmd.join (body : (σ → Cmd α) → Cmd α) (rest : σ → Cmd α) : Cmd α := body rest

structure Program (A B : Type) where
  spec : Contract A B
  -- The body receives the entry world as a ghost value. Only loop
  -- invariants read it, to state old contents.
  body : World → A → Cmd B
  deps : Calls → Prop := fun _ => True
  -- Presentation metadata only; execution and total correctness ignore it.
  argNames : List String := []
  -- The Go name of each callee by call identity, for naming its conditions.
  helperNames : List String := []

inductive Stack : Type → Type 1 where
  | halt {α} (post : α → World → Prop) : Stack α
  | push {α β} (resume : α → Cmd β) (rest : Stack β) : Stack α

def resume (n : Nat) (test inv : Nat → σ → World → Expr Bool) (holds : Nat → σ → World → Access)
    (m : Nat → σ → World → Expr Int)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : LoopResult σ α → Cmd α
  | .step s => .loop (n+1) s test inv holds m body exit
  | .stop s => exit s
  | .returned a => .ret (fun _ => .pure a)

-- Capture the initial length once. The hidden counter is a natural number
-- independent of any assignments to the Go range variables.
def rangeLoop (size : Nat) (s : σ) (inv : Nat → σ → World → Expr Bool)
    (holds : Nat → σ → World → Access)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : Cmd α :=
  .loop 0 s (fun n _ _ => .pure (decide (n < size)))
    (fun n x w => GV.both (.pure (decide (n ≤ size))) (inv n x w)) holds
    (fun n _ _ => .pure ((size : Int) - n)) body exit

-- Every constructor accounts for one control step. A store needs the full
-- share at its location. A call runs the callee with the lent shares only
-- and continues with what was kept and what came back.
inductive Finishes (o : Calls) : {α : Type} → World → Cmd α → Stack α → Prop where
  | done : safe (e w) → post (eval (e w)) w → Finishes o w (.ret e) (.halt post)
  | pop : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.ret e) (.push k rest)
  | bind : safe (e w) → Finishes o w (k (eval (e w))) rest → Finishes o w (.bind e k) rest
  | yes : claim (e w) → Finishes o w y k → Finishes o w (.branch e y n) k
  | no : safe (e w) → eval (e w) = false → Finishes o w n k → Finishes o w (.branch e y n) k
  | store : safe (l w) → safe (v w) → w.full (eval (l w)) →
      Finishes o (w.write (eval (l w)) (eval (v w))) next k → Finishes o w (.store l v next) k
  | alloc : Finishes o (w.alloc (init w)) (next w.next) k → Finishes o w (.alloc init next) k
  | call : safe (a w) → Lends w lent →
      o _ _ callee (w.hold lent) (eval (a w)) = some (r, w') → Lends w' back →
      Finishes o (w'.hold (settle w.own lent back)) (next r) k →
      Finishes o w (.call callee c a next) k
  | enter : claim (t n s w) →
      Finishes o w (b n s) (.push (resume n t i h m b exit) k) →
      Finishes o w (.loop n s t i h m b exit) k
  | leave : safe (t n s w) → eval (t n s w) = false → Finishes o w (exit s) k →
      Finishes o w (.loop n s t i h m b exit) k

-- The semantic statement mentions no verification conditions. For every
-- valid world with exactly the permissions of the contract, the precondition
-- is safe, and when it holds the body finishes, meets the postcondition and
-- has the permissions to return.
def TotalCorrect (p : Program A B) :=
  ∀ w q a o, Part q → w.valid → (p.spec.needs w a).Is q w.own → p.deps o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      Finishes o w (p.body w a) (.halt fun r w' => ∃ back, Returns p.spec q w a r w' back))

/-! ## Verification conditions -/

-- Stored values of existing objects change only in `region`, and their
-- shares only in `moved`. New objects are unconstrained.
def Frame (region moved : Loc → Prop) (w w' : World) :=
  w.next ≤ w'.next ∧ w'.growth = w.growth ∧ ∀ l : Loc, l.1 < w.next →
    (¬ moved l → w'.own l = w.own l) ∧ (¬ region l → w'.heap l = w.heap l)

-- The function being checked: its amount for reads, its entry world, what it
-- borrows in each world and what it took for good.
structure Scope where
  part : Shares
  start : World
  keeps : World → Access
  takes : Access

def Scope.needs (x : Scope) : Access := (x.keeps x.start.seen).both x.takes

-- Where shares may differ from the entry once the borrows hold again.
def Scope.moved (x : Scope) (w : World) (l : Loc) : Prop :=
  x.takes.any l ∨ (x.keeps x.start.seen).Lost (x.keeps w.seen) l

-- The function has its borrows and `a`. The premises come for free.
def Scope.Has (x : Scope) (moved : Loc → Prop) (w : World) (a : Access) : Prop :=
  Frame x.needs.writes moved x.start w → w.valid → ((x.keeps w.seen).both a).Held x.part w

-- What a call hands to its caller. `needs` is what it was lent: a location
-- that existed before can only come from there.
structure Gains (q : Shares) (needs gives : Access) (w w' : World) : Prop where
  full : ∀ l, gives.writes l → w'.full l
  pos : ∀ l, gives.reads l → 0 < w'.own l
  part : ∀ l, gives.reads l → (needs.reads l → q l ≤ w.own l) → q l ≤ w'.own l
  source : ∀ l, gives.any l → w.next ≤ l.1 ∨ needs.any l

def Inv (i : Expr Bool) (m : Expr Int) := claim i ∧ safe m ∧ 0 ≤ eval m

-- `moved` covers every location whose share may differ from the entry.
def vc (o : Calls) (x : Scope) {α : Type} :
    (Loc → Prop) → World → Cmd α → (α → (Loc → Prop) → World → Prop) → Prop
  | _, _, .reject, _ => False
  | d, w, .ret e, q => safe (e w) ∧ q (eval (e w)) d w
  | d, w, .bind e k, q => safe (e w) ∧ vc o x d w (k (eval (e w))) q
  | d, w, .branch e y n, q => safe (e w) ∧
      (eval (e w) = true → vc o x d w y q) ∧ (eval (e w) = false → vc o x d w n q)
  | d, w, .store l v k, q => safe (l w) ∧ safe (v w) ∧ w.full (eval (l w)) ∧
      vc o x d (w.write (eval (l w)) (eval (v w))) k q
  | d, w, .alloc init k, q => vc o x d (w.alloc (init w)) (k w.next) q
  | d, w, .call id c a k, q => safe (a w) ∧ Meets o id c ∧ (c.needs w (eval (a w))).Lent w ∧
      (∀ lent, (c.needs w (eval (a w))).Permits lent → claim (c.pre (w.hold lent) (eval (a w)))) ∧
      ∀ r w' lent back, claim (c.post (w.hold lent) (eval (a w)) r (w'.hold back)) →
        (c.returns w (eval (a w)) r w').apart →
        Gains x.part (c.needs w (eval (a w))) (c.gives w.seen (eval (a w)) r w'.seen) w w' →
        Frame (c.needs w (eval (a w))).writes (c.moved w (eval (a w)) w') w w' → w'.valid →
        vc o x (fun l => d l ∨ c.moved w (eval (a w)) w' l) w' (k r) q
  | d, w, .loop n s t i h m b exit, q =>
      Inv (i n s w) (m n s w) ∧ x.Has d w (h n s w) ∧
      ∀ j y w', Frame x.needs.writes (x.moved w') x.start w' → w'.valid →
        ((x.keeps w'.seen).both (h j y w')).Held x.part w' → Inv (i j y w') (m j y w') →
        safe (t j y w') ∧
        (eval (t j y w') = true → vc o x (x.moved w') w' (b j y) (fun result d w'' => match result with
          | .step u => (Inv (i (j+1) u w'') (m (j+1) u w'') ∧ x.Has d w'' (h (j+1) u w'')) ∧
              eval (m (j+1) u w'') < eval (m j y w')
          | .stop u => vc o x d w'' (exit u) q
          | .returned r => q r d w'')) ∧
        (eval (t j y w') = false → vc o x (x.moved w') w' (exit y) q)

/-! ## Append

`append(s, x)` writes in place when the backing has room after the
visible prefix, and otherwise copies the prefix into a fresh backing whose
capacity the runtime chooses. Like the old model, it reads every visible
element and needs the full share of the slot it writes in place. -/

def Slice.extend (s : Slice α) (h : s.size < s.capacity) : Slice α :=
  ⟨s.id, s.offset, s.size + 1, s.capacity, false, by
    obtain ⟨_, hLimit, _⟩ := s.fits
    exact ⟨h, hLimit, fun h => nomatch h⟩⟩

def appendCheck (w : World) (limit : Nat) (s : Slice α) : Expr Unit :=
  .guard ((∀ i, i < s.size → 0 < w.own (s.at i)) ∧ (s.size < s.capacity → w.full (s.at s.size)) ∧
    (s.capacity ≤ s.size → s.size + 1 ≤ limit) ∧ s.size + 1 < wordLimit) ()

-- The runtime's capacity for a grown backing, at least the new length.
def grown (w : World) (layout : Nat) (s : Slice α) : Nat :=
  min (wordLimit - 1) (max (s.size + 1) (w.growth layout (s.size + 1)))

-- The prefix, then the new element, then zero values.
def copied [Mem α] (s : Slice α) (x zero : α) (w : World) (i : Nat) : Val :=
  if i < s.size then w.heap (s.at i) else if i = s.size then Mem.enc x else Mem.enc zero

def appendCmd [Mem α] (layout limit : Nat) (zero : α) (s : Slice α) (x : α) (k : Slice α → Cmd β) :
    Cmd β :=
  .bind (fun w => appendCheck w limit s) fun _ =>
    if h : s.size < s.capacity then
      .store (fun _ => .pure (s.at s.size)) (fun _ => .pure (Mem.enc x)) (k (s.extend h))
    else
      .bind (fun w => .bind (.growth layout (s.size + 1) (w.growth layout (s.size + 1)))
        (fun _ => .pure (grown w layout s))) fun cap =>
        .alloc (copied s x zero) fun id =>
          .bind (fun _ => freshSlice α id wordLimit (s.size + 1 : Nat) (cap : Nat)) k

/-! ## Soundness -/

theorem evolves_write {w : World} {l : Loc} (v : Val) (h : w.full l) : Evolves w (w.write l v) := by
  refine ⟨Nat.le_refl _, rfl, fun x _ => ⟨by simp only [World.write]; grind, fun hw => ?_⟩⟩
  have : x ≠ l := by intro e; subst e; unfold World.full at h; grind
  simp [World.write, this]

theorem evolves_alloc {w : World} (init : Nat → Val) : Evolves w (w.alloc init) := by
  refine ⟨Nat.le_succ _, rfl, fun x hx => ?_⟩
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

theorem evolves_call {w w' : World} {m back : Shares} (hm : Lends w m)
    (hf : Evolves (w.hold m) w') (hb : Lends w' back) :
    Evolves w (w'.hold (settle w.own m back)) := by
  refine ⟨hf.1, hf.2.1, fun l hl => ?_⟩
  have h1 := hf.2.2 l hl; have h2 := hm l; have h3 := hb l
  simp only [World.hold, settle] at *
  exact ⟨by grind, fun hw => h1.2 (by grind)⟩

theorem valid_call {w w' : World} {m back : Shares} (hw : w.valid) (hm : Lends w m)
    (hf : Evolves (w.hold m) w') (hv : w'.valid) (hb : Lends w' back) :
    (w'.hold (settle w.own m back)).valid := by
  intro l
  have h0 := hw l; have h2 := hm l; have h3 := hb l; have h4 := hv l
  by_cases hl : l.1 < w.next
  · have h1 := (hf.2.2 l hl).1
    simp only [World.hold, settle] at *
    refine ⟨by grind, by grind, fun hn => ?_⟩
    exact absurd hl (Nat.not_lt_of_le (Nat.le_trans hf.1 hn))
  · have h5 := h0.2.2 (Nat.le_of_not_lt hl)
    simp only [World.hold, settle] at *
    refine ⟨by grind, by grind, fun hn => ?_⟩
    have := h4.2.2 hn; grind

-- What a caller lends: a full share to write, and for reading a part that
-- leaves it some. The part `q` is that of the caller itself.
open Classical in
noncomputable def lentPart (q : Shares) (w : World) : Shares := fun l =>
  if 0 < w.own l ∧ w.own l < 1 then w.own l / 2 else q l

open Classical in
noncomputable def amount (a : Access) (q : Shares) : Shares := fun l =>
  if a.writes l then 1 else if a.reads l then q l else 0

theorem lentPart_part {q : Shares} {w : World} (hq : Part q) : Part (lentPart q w) := by
  intro l; have := hq l; unfold lentPart; split
  · have h : w.own l / 2 + w.own l / 2 = w.own l := by grind
    grind
  · grind

theorem amount_is {a : Access} {q : Shares} (h : a.apart) : a.Is q (amount a q) := by
  refine ⟨h, fun l => ⟨fun hw => by simp [amount, hw], fun hw hr => by simp [amount, hw, hr],
    fun hw hr => by simp [amount, hw, hr]⟩⟩

theorem lends_amount {a : Access} {q : Shares} {w : World} (hq : Part q) (hw : w.valid)
    (h : a.Lent w) : Lends w (amount a (lentPart q w)) := by
  intro l
  have hv := hw l; have hp := lentPart_part (w := w) hq l
  unfold amount
  split
  · rename_i hl; have := h.2.1 l hl; unfold World.full at this; grind
  · split
    · rename_i hl; have := h.2.2 l hl; have := hq l
      refine ⟨by grind, ?_⟩
      unfold lentPart; split
      · have h : w.own l / 2 + w.own l / 2 = w.own l := by grind
        grind
      · grind
    · exact ⟨by grind, hv.1⟩

theorem lent_permits {a : Access} {q : Shares} (hq : Part q) : a.Permits (amount a q) := by
  intro l hl; have := hq l
  unfold amount; split
  · grind
  · rcases hl with h | h
    · simp [h]; grind
    · contradiction

/-! `both` states a sum of shares without mentioning amounts. The next two
theorems justify this: a world can lend `a.both b` exactly when it can lend
two separate parts, one for `a` and one for `b`. -/

theorem Access.Lent.split {a b : Access} {w : World} (hw : w.valid) (h : (a.both b).Lent w) :
    ∃ q m n, Part q ∧ a.Is q m ∧ b.Is q n ∧ ∀ l, m l + n l ≤ w.own l := by
  let half : Shares := fun _ => 1 / 2
  have hh : Part half := fun l => by simp only [half]; grind
  let q : Shares := fun l => lentPart half w l / 2
  have hp := lentPart_part (w := w) hh
  have hq : Part q := fun l => by
    have := hp l; have e : q l + q l = lentPart half w l := by simp only [q]; grind
    grind
  refine ⟨q, amount a q, amount b q, hq, amount_is h.1.1, amount_is h.1.2.1, fun l => ?_⟩
  have hl := lends_amount hh hw h l
  have hd := h.1.2.2 l
  have h1 := hq l; have h2 := hp l
  have e : q l + q l = lentPart half w l := by simp only [q]; grind
  have o := h.2.1 l; have r := h.2.2 l; have v := hw l
  by_cases aw : a.writes l
  · have nb := hd.1 aw
    simp only [Access.any, not_or] at nb
    have := o (Or.inl aw); unfold World.full at this
    simp [amount, aw, nb.1, nb.2]; grind
  · by_cases bw : b.writes l
    · have na := hd.2 bw
      simp only [Access.any, not_or] at na
      have := o (Or.inr bw); unfold World.full at this
      simp [amount, bw, na.1, na.2]; grind
    · have hm : ((a.both b).reads l) → lentPart half w l ≤ w.own l := fun hr => by
        have := hl.2; simp only [amount, show ¬ (a.both b).writes l from fun h => h.elim aw bw,
          hr, if_false, if_true] at this; exact this
      by_cases ar : a.reads l <;> by_cases br : b.reads l <;> simp [amount, aw, bw, ar, br]
      · have := hm (Or.inl ar); grind
      · have := hm (Or.inl ar); grind
      · have := hm (Or.inr br); grind
      · have := v.1; grind

theorem Access.Lent.join {a b : Access} {w : World} {q r m n : Shares} (hw : w.valid)
    (hq : Part q) (hr : Part r) (ha : a.Is q m) (hb : b.Is r n)
    (h : ∀ l, m l + n l ≤ w.own l) : (a.both b).Lent w := by
  have ma : ∀ l, 0 ≤ m l ∧ (a.any l → 0 < m l) := fun l => by
    have h1 := ha.2 l; have h2 := hq l; unfold Access.any
    by_cases x : a.writes l
    · have := h1.1 x; grind
    · by_cases y : a.reads l
      · have := h1.2.1 x y; grind
      · have := h1.2.2 x y; grind
  have mb : ∀ l, 0 ≤ n l ∧ (b.any l → 0 < n l) := fun l => by
    have h1 := hb.2 l; have h2 := hr l; unfold Access.any
    by_cases x : b.writes l
    · have := h1.1 x; grind
    · by_cases y : b.reads l
      · have := h1.2.1 x y; grind
      · have := h1.2.2 x y; grind
  refine ⟨⟨ha.1, hb.1, fun l => ⟨fun hl hx => ?_, fun hl hx => ?_⟩⟩, fun l hl => ?_, fun l hl => ?_⟩
  · have := (ha.2 l).1 hl; have := (mb l).2 hx; have := h l; have := (hw l).2.1; grind
  · have := (hb.2 l).1 hl; have := (ma l).2 hx; have := h l; have := (hw l).2.1; grind
  · have h1 := h l; have h2 := (hw l).2.1; have h3 := (ma l).1; have h4 := (mb l).1
    unfold World.full
    rcases hl with hl | hl
    · have := (ha.2 l).1 hl; grind
    · have := (hb.2 l).1 hl; grind
  · have h1 := h l; have h3 := (ma l).1; have h4 := (mb l).1
    rcases hl with hl | hl
    · have := (ma l).2 (Or.inl hl); grind
    · have := (mb l).2 (Or.inl hl); grind


-- The amounts of one location around a call.
theorem call_shares {c : Contract A B} {q : Shares} {w w' : World} {a : A} {r : B} {back : Shares}
    (hq : Part q) (hw : w.valid) (hl : (c.needs w a).Lent w)
    (hr : Returns c (lentPart q w) (w.hold (amount (c.needs w a) (lentPart q w))) a r w' back)
    {l : Loc} (old : l.1 < w.next) :
    back l ≤ amount (c.needs w a) (lentPart q w) l := by
  have h1 := (hr.1.2.2 l old).1; have h2 := (hr.2.2.1 l).2
  simp only [World.hold] at h1; grind

theorem call_gains {c : Contract A B} {q : Shares} {w w' : World} {a : A} {r : B} {back : Shares}
    (hq : Part q) (hv0 : w.valid) (hl : (c.needs w a).Lent w)
    (hr : Returns c (lentPart q w) (w.hold (amount (c.needs w a) (lentPart q w))) a r w' back) :
    Gains q (c.needs w a) (c.gives w.seen a r w'.seen) w
      (w'.hold (settle w.own (amount (c.needs w a) (lentPart q w)) back)) := by
  have hm := lends_amount hq hv0 hl
  have hv := valid_call hv0 hm hr.1 hr.2.1 hr.2.2.1
  have hp := lentPart_part (w := w) hq
  have pos : ∀ l, (c.gives w.seen a r w'.seen).any l → 0 < back l := fun l h => by
    have hb := hr.2.2.2.1.2 l; have := hp l
    by_cases hw : (c.returns w a r w').writes l
    · have := hb.1 hw; grind
    · rcases h with h | h
      · have := hb.2.1 hw (Or.inr h); grind
      · exact absurd (Or.inr h) hw
  refine ⟨fun l h => ?_, fun l h => ?_, fun l h hn => ?_, fun l h => ?_⟩
  · have := (hr.2.2.2.1.2 l).1 (Or.inr h); have := hm l; have := (hv l).2.1
    simp only [World.full, World.hold, settle] at *; grind
  · have := pos l (Or.inl h); have := hm l
    simp only [World.hold, settle]; grind
  · have hb := hr.2.2.2.1.2 l; have h2 := hm l; have h3 := hq l; have h4 := hp l
    have hback : lentPart q w l ≤ back l := by
      by_cases hw : (c.returns w a r w').writes l
      · have := hb.1 hw; grind
      · have := hb.2.1 hw (Or.inr h); grind
    simp only [World.hold, settle]
    by_cases hw : (c.needs w a).writes l
    · have e : lentPart q w l = q l := by
        have := hl.2.1 l hw; unfold World.full at this; unfold lentPart; split <;> grind
      grind
    · by_cases hs : (c.needs w a).reads l
      · have := hn hs
        have e : amount (c.needs w a) (lentPart q w) l = lentPart q w l := by simp [amount, hw, hs]
        grind
      · have e : amount (c.needs w a) (lentPart q w) l = 0 := by simp [amount, hw, hs]
        by_cases old : l.1 < w.next
        · have := call_shares hq hv0 hl hr old; grind
        · have z := (hv0 l).2.2 (Nat.le_of_not_lt old)
          have e' : lentPart q w l = q l := by unfold lentPart; split <;> grind
          grind
  · by_cases old : l.1 < w.next
    · refine Or.inr ?_
      have h1 := call_shares hq hv0 hl hr old; have h2 := pos l h
      by_cases hw : (c.needs w a).writes l
      · exact Or.inr hw
      · by_cases hs : (c.needs w a).reads l
        · exact Or.inl hs
        · have e : amount (c.needs w a) (lentPart q w) l = 0 := by simp [amount, hw, hs]
          grind
    · exact Or.inl (Nat.le_of_not_lt old)

theorem call_frame {c : Contract A B} {q : Shares} {w w' : World} {a : A} {r : B} {back : Shares}
    (hq : Part q) (hv0 : w.valid) (hl : (c.needs w a).Lent w)
    (hr : Returns c (lentPart q w) (w.hold (amount (c.needs w a) (lentPart q w))) a r w' back) :
    Frame (c.needs w a).writes (c.moved w a w') w
      (w'.hold (settle w.own (amount (c.needs w a) (lentPart q w)) back)) := by
  have hm := lends_amount hq hv0 hl
  have hp := lentPart_part (w := w) hq
  refine ⟨hr.1.1, hr.1.2.1, fun l old => ⟨fun kept => ?_, fun out => ?_⟩⟩
  · have hb := hr.2.2.2.1.2 l
    have h1 := call_shares hq hv0 hl hr old; have h2 := hp l; have h3 := (hr.2.2.1 l).1
    simp only [World.hold, settle]
    suffices back l = amount (c.needs w a) (lentPart q w) l by grind
    simp only [Contract.moved, Access.Lost, not_or, not_and, Classical.not_not] at kept
    by_cases hw : (c.needs w a).writes l
    · have k : (c.keeps w.seen a).writes l := hw.resolve_right fun h => kept.1 (Or.inr h)
      have := hb.1 (Or.inl (kept.2.1 k))
      simp only [amount, hw, if_true]; exact this
    · by_cases hs : (c.needs w a).reads l
      · have k : (c.keeps w.seen a).reads l := hs.resolve_right fun h => kept.1 (Or.inl h)
        have e : amount (c.needs w a) (lentPart q w) l = lentPart q w l := by simp [amount, hw, hs]
        by_cases hw' : (c.returns w a r w').writes l
        · have := hb.1 hw'; grind
        · have := hb.2.1 hw' (Or.inl (kept.2.2 k)); grind
      · have e : amount (c.needs w a) (lentPart q w) l = 0 := by simp [amount, hw, hs]
        grind
  · refine (hr.1.2.2 l old).2 ?_
    have h2 := hp l
    simp only [World.hold, amount, if_neg out]; split <;> grind

def Scope.Entry (x : Scope) := Part x.part ∧ x.start.valid ∧ x.needs.Is x.part x.start.own

-- Only locations that were taken for writing can have changed.
theorem Scope.heap {x : Scope} (hx : x.Entry) {w : World} (h : Evolves x.start w) {l : Loc}
    (old : l.1 < x.start.next) (out : ¬ x.needs.writes l) : w.heap l = x.start.heap l := by
  refine (h.2.2 l old).2 ?_
  have := hx.1 l; have h2 := hx.2.2.2 l
  by_cases hr : x.needs.reads l
  · have := h2.2.1 out hr; grind
  · have := h2.2.2 out hr; grind

-- Holding the borrows again restores their shares.
theorem Scope.frame {x : Scope} (hx : x.Entry) {w : World} (h : Evolves x.start w) (hv : w.valid)
    {a : Access} (held : ((x.keeps w.seen).both a).Held x.part w) :
    Frame x.needs.writes (x.moved w) x.start w := by
  refine ⟨h.1, h.2.1, fun l old => ⟨fun kept => ?_, x.heap hx h old⟩⟩
  have h1 := (h.2.2 l old).1; have h2 := hx.2.2.2 l; have h3 := hv l; have h4 := hx.1 l
  simp only [Scope.moved, Access.Lost, not_or, not_and, Classical.not_not] at kept
  by_cases hw : x.needs.writes l
  · have k : (x.keeps x.start.seen).writes l := hw.resolve_right fun h => kept.1 (Or.inr h)
    have := held.2.1 l (Or.inl (kept.2.1 k)); have := h2.1 hw
    unfold World.full at *; grind
  · by_cases hs : x.needs.reads l
    · have k : (x.keeps x.start.seen).reads l := hs.resolve_right fun h => kept.1 (Or.inl h)
      have := held.2.2 l (Or.inl (kept.2.2 k)); have := h2.2.1 hw hs; grind
    · have := h2.2.2 hw hs; grind

theorem Frame.write {r d : Loc → Prop} {start w : World} {l : Loc} {v : Val}
    (h : Frame r d start w) (he : ∀ x, x.1 < start.next → ¬ r x → (w.write l v).heap x = start.heap x) :
    Frame r d start (w.write l v) :=
  ⟨h.1, h.2.1, fun x hx => ⟨(h.2.2 x hx).1, he x hx⟩⟩

theorem sound (o : Calls) (x : Scope) (hx : x.Entry) {α : Type} (c : Cmd α)
    (q : α → (Loc → Prop) → World → Prop) (k : Stack α) (d : Loc → Prop) (w : World)
    (hE : Evolves x.start w) (hF : Frame x.needs.writes d x.start w) (hV : w.valid)
    (next : ∀ a d w', Evolves x.start w' → Frame x.needs.writes d x.start w' → w'.valid →
      q a d w' → Finishes o w' (.ret (fun _ => .pure a)) k)
    (h : vc o x d w c q) : Finishes o w c k := by
  induction c generalizing w d with
  | reject => exact False.elim h
  | ret e =>
    obtain ⟨hSafe, hPost⟩ := h
    cases next _ _ _ hE hF hV hPost with
    | done _ hFinal => exact .done hSafe hFinal
    | pop _ hRest => exact .pop hSafe hRest
  | bind e f ih => exact .bind h.1 (ih _ _ _ d w hE hF hV next h.2)
  | branch e yes no ihYes ihNo =>
    obtain ⟨hSafe, hYes, hNo⟩ := h
    cases hGuard : eval (e w) with
    | true => exact .yes ⟨hSafe, hGuard⟩ (ihYes _ _ d w hE hF hV next (hYes hGuard))
    | false => exact .no hSafe hGuard (ihNo _ _ d w hE hF hV next (hNo hGuard))
  | store l v rest ih =>
    obtain ⟨hL, hE', hFull, hRest⟩ := h
    have hW := hE.trans (evolves_write (eval (v w)) hFull)
    exact .store hL hE' hFull
      (ih _ _ d _ hW ⟨hF.1, hF.2.1, fun y hy => ⟨(hF.2.2 y hy).1, x.heap hx hW hy⟩⟩ hV next hRest)
  | alloc init rest ih =>
    have hW := hE.trans (evolves_alloc (w := w) (init w))
    refine .alloc (ih w.next _ _ d _ hW ⟨hW.1, hW.2.1, fun y hy => ⟨fun hd => ?_, x.heap hx hW hy⟩⟩
      (valid_alloc _ hV) next h)
    have : y.1 ≠ w.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hE.1)
    simp only [World.alloc, if_neg this]; exact (hF.2.2 y hy).1 hd
  | call id spec args f ih =>
    obtain ⟨hSafe, hMeets, hLent, hPre, hRest⟩ := h
    have hm := lends_amount hx.1 hV hLent
    have hp := lentPart_part (w := w) hx.1
    obtain ⟨r, w', back, hRun, hRet⟩ := hMeets (w.hold _) _ _ hp (valid_hold hV hm)
      (amount_is hLent.1) (hPre _ (lent_permits hp))
    have hW := hE.trans (evolves_call hm hRet.1 hRet.2.2.1)
    have hC := call_frame hx.1 hV hLent hRet
    have gains := call_gains hx.1 hV hLent hRet
    have hV' := valid_call hV hm hRet.1 hRet.2.1 hRet.2.2.1
    refine .call hSafe hm hRun hRet.2.2.1 (ih r _ _ _ _ hW
      ⟨hW.1, hW.2.1, fun y hy => ⟨fun hd => ?_, x.heap hx hW hy⟩⟩ hV' next
      (hRest r _ _ back hRet.2.2.2.2 hRet.2.2.2.1.1 gains hC hV'))
    rw [not_or] at hd
    exact ((hC.2.2 y (Nat.lt_of_lt_of_le hy hE.1)).1 hd.2).trans ((hF.2.2 y hy).1 hd.1)
  | loop n s test inv holds measure body exit ihBody ihExit =>
    obtain ⟨hInitial, hHolds, hStep⟩ := h
    have hTerminates : ∀ bound : Nat, ∀ j y w', Evolves x.start w' → w'.valid →
        ((x.keeps w'.seen).both (holds j y w')).Held x.part w' →
        Inv (inv j y w') (measure j y w') → (eval (measure j y w')).toNat = bound →
        Finishes o w' (.loop j y test inv holds measure body exit) k := by
      intro bound
      induction bound using Nat.strongRecOn with
      | ind bound ihSmaller =>
        intro j y w' hE hV hHeld hInv hBound
        have hF := x.frame hx hE hV hHeld
        obtain ⟨hSafe, hEnter, hLeave⟩ := hStep j y w' hF hV hHeld hInv
        cases hGuard : eval (test j y w') with
        | false => exact .leave hSafe hGuard (ihExit y _ _ _ w' hE hF hV next (hLeave hGuard))
        | true =>
          refine .enter ⟨hSafe, hGuard⟩ (ihBody j y _ _ _ w' hE hF hV ?_ (hEnter hGuard))
          intro result d w'' hE' hF' hV' hResult
          refine .pop trivial ?_
          cases result with
          | step u =>
            obtain ⟨⟨hNext, hHas⟩, hSmaller⟩ := hResult
            have := hNext.2.2; have := hInv.2.2
            exact ihSmaller _ (by omega) (j+1) u w'' hE' hV' (hHas hF' hV') hNext rfl
          | stop u => exact ihExit u _ _ d w'' hE' hF' hV' next hResult
          | returned r => exact next r d w'' hE' hF' hV' hResult
    exact hTerminates _ n s w hE hV (hHolds hF hV) hInitial rfl

-- What a function has to show when it returns.
def Exit (p : Program A B) (x : Scope) (a : A) (r : B) (moved : Loc → Prop) (w : World) : Prop :=
  x.Has moved w (p.spec.gives x.start.seen a r w.seen) ∧
    ∀ back, (p.spec.returns x.start a r w).Permits back → claim (p.spec.post x.start a r (w.hold back))

def Program.scope (p : Program A B) (q : Shares) (w : World) (a : A) : Scope :=
  ⟨q, w, fun w' => p.spec.keeps w' a, p.spec.takes w.seen a⟩

-- The driver proves this premise. TotalCorrect itself never mentions vc.
theorem total (p : Program A B)
    (h : ∀ w q a o, Part q → w.valid → (p.spec.needs w a).Is q w.own → p.deps o →
      safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
        vc o (p.scope q w a) (fun _ => False) w (p.body w a) (Exit p (p.scope q w a) a))) :
    TotalCorrect p := by
  intro w q a o hq hV hIs hDeps
  obtain ⟨hSafe, hBody⟩ := h w q a o hq hV hIs hDeps
  refine ⟨hSafe, fun hPre => ?_⟩
  refine sound o (p.scope q w a) ⟨hq, hV, hIs⟩ (p.body w a) _ _ _ w (Evolves.refl w)
    ⟨Nat.le_refl _, rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩ hV ?_ (hBody hPre)
  intro r d w' hE hF hV' ⟨hHas, hPost⟩
  have held := hHas hF hV'
  refine .done trivial ⟨amount (p.spec.returns w a r w') q, hE, hV', fun l => ?_, amount_is held.1,
    hPost _ (lent_permits hq)⟩
  have h1 := hV' l; have h2 := hq l; have h3 := held.2.1 l; have h4 := held.2.2 l
  unfold amount; split
  · rename_i hl; have := h3 hl; unfold World.full at this; grind
  · split
    · rename_i hl; have := h4 hl
      exact ⟨by grind, this⟩
    · exact ⟨by grind, h1.1⟩

end GV.Mem
