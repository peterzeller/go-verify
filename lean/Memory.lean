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
of `go_mem_vcs` and `go_mem_close`.
-/

namespace GV.Mem
open GV (Word Loc Expr eval safe claim)

/-! ## Stored values -/

-- One case per kind of Go value the translator stores: integers of each
-- width, booleans, byte strings, floats, structs as nested pairs, arrays,
-- interface values with the name of their dynamic type, and the descriptors
-- of pointers, slices and maps. A map's entries live in slot 0 of its object.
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
  | array (xs : List Val)
  | box (type : String) (v : Val)
  | error (type : String) (n : Nat)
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

-- An array is a value of a fixed length.
@[ext] structure Arr (n : Nat) (α : Type) where
  items : List α
  size : items.length = n

namespace Arr
def fill (n : Nat) (z : α) : Arr n α := ⟨List.replicate n z, List.length_replicate⟩
def set (a : Arr n α) (i : Nat) (x : α) : Arr n α := ⟨a.items.set i x, by simp [a.size]⟩

instance [BEq α] : BEq (Arr n α) := ⟨fun a b => a.items == b.items⟩
instance [BEq α] [LawfulBEq α] : LawfulBEq (Arr n α) where
  eq_of_beq h := Arr.ext (eq_of_beq h)
  rfl {a} := (beq_self_eq_true a.items :)

@[simp] theorem length_items {a : Arr n α} : a.items.length = n := a.size
@[simp] theorem getD_fill {n i : Nat} {z : α} : (fill n z).items.getD i z = z := by
  simp only [fill, List.getD, List.getElem?_replicate]; split <;> rfl
@[simp] theorem getD_set {a : Arr n α} {i j : Nat} {x z : α} :
    (a.set i x).items.getD j z = if j = i ∧ i < n then x else a.items.getD j z := by
  have := a.size
  simp only [set, List.getD, List.getElem?_set]
  grind
-- Equal arrays have equal elements.
theorem eq_iff (z : α) {a b : Arr n α} : a = b ↔ ∀ i, i < n → a.items.getD i z = b.items.getD i z := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    apply Arr.ext
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have := h i (by simpa using h₁)
    simp only [List.getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at this
    exact this

instance [Mem α] : Mem (Arr n α) where
  enc a := .array (a.items.map Mem.enc)
  dec
    | .array xs => if h : xs.length = n then ⟨xs.map Mem.dec, by simp [h]⟩ else fill n (Mem.dec .none)
    | _ => fill n (Mem.dec .none)
  dec_enc a := by
    refine (dif_pos (by simp)).trans (Arr.ext ?_)
    simp only [List.map_map]
    rw [show (Mem.dec ∘ Mem.enc : α → α) = _root_.id from funext Mem.dec_enc, List.map_id]
end Arr

-- Reading or replacing an element checks its index, so an array needs no share.
def Arr.at (a : Arr n α) (z : α) (i : Int) : Expr α :=
  .guard (0 ≤ i ∧ i.toNat < n) (a.items.getD i.toNat z)
def Arr.put (a : Arr n α) (i : Int) (x : α) : Expr (Arr n α) :=
  .guard (0 ≤ i ∧ i.toNat < n) (a.set i.toNat x)

-- An interface value is nil or a value with the name of its dynamic type.
abbrev Iface := Option (String × Val)

instance : Mem Iface where
  enc | some (t, v) => .box t v | none => .none
  dec | .box t v => some (t, v) | _ => none
  dec_enc x := by cases x <;> rfl

instance : Mem (Option (String × Nat)) where
  enc | some (t, n) => .error t n | none => .none
  dec | .error t n => some (t, n) | _ => none
  dec_enc x := by cases x <;> rfl

def Iface.of [Mem α] (type : String) (x : α) : Iface := some (type, Mem.enc x)
def Iface.is (type : String) : Iface → Bool | some (t, _) => t == type | none => false
def Iface.get (α : Type) [Mem α] (type : String) (x : Iface) : Expr α :=
  .guard (x.is type = true) (Mem.dec ((x.map Prod.snd).getD .none))
def Iface.getD [Mem α] (type : String) (x : Iface) (z : α) : α :=
  if x.is type then Mem.dec ((x.map Prod.snd).getD .none) else z

@[simp] theorem Iface.is_of [Mem α] {s t : String} {x : α} : (Iface.of s x).is t = (s == t) := rfl
theorem Iface.is_iff {t : String} {x : Iface} : Iface.is t x = true ↔ ∃ v, x = some (t, v) := by
  cases x <;> simp [Iface.is]
  rename_i p; cases p; simp [Prod.ext_iff]
@[simp] theorem Iface.isNone_of [Mem α] {s : String} {x : α} : (Iface.of s x).isNone = false := rfl
@[simp] theorem Iface.dec_of [Mem α] {s : String} {x : α} :
    Mem.dec (((Iface.of s x).map Prod.snd).getD .none) = x := Mem.dec_enc x
@[simp] theorem Iface.of_inj [Mem α] {s t : String} {x y : α} : Iface.of s x = Iface.of t y ↔ s = t ∧ x = y := by
  constructor
  · intro h
    have h := Option.some.inj h
    exact ⟨congrArg Prod.fst h, by simpa [Mem.dec_enc] using congrArg (fun p => (Mem.dec p.2 : α)) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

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
  -- Nil has one address, so equal pointers in Go are the same value.
  address : nil = true → id = 0

-- The Go zero value of a pointer is nil.
instance : Inhabited (Ref α) := ⟨⟨0, true, fun _ => rfl⟩⟩

instance : Mem (Ref α) where
  enc p := .ref p.id p.nil
  dec
    | .ref id nil => if h : nil = true → id = 0 then ⟨id, nil, h⟩ else default
    | _ => default
  dec_enc p := dif_pos p.address

-- Slot `i` of a pointed-to struct is field `i`. A pointer to a scalar uses slot 0.
def Ref.at (p : Ref α) (i : Nat) : Loc := (p.id, i)

-- The pointer to a new object. Its slots hold the encoded fields.
def Ref.new (α : Type) (id : Nat) : Ref α := ⟨id, false, nofun⟩

def cells (init : List Val) : World → Nat → Val := fun _ i => init.getD i .none

-- Pointer comparison. Two nil pointers are equal.
def Ref.same (p q : Ref α) : Bool :=
  (p.nil && q.nil) || (!p.nil && !q.nil && p.id == q.id)

theorem Ref.same_iff {p q : Ref α} : p.same q = true ↔ p = q := by
  obtain ⟨i, a, hi⟩ := p
  obtain ⟨j, b, hj⟩ := q
  cases a <;> cases b <;> simp [Ref.same]
  exact (hi rfl).trans (hj rfl).symm
theorem Ref.differ_iff {p q : Ref α} : p.same q = false ↔ ¬ p = q := by
  rw [← Ref.same_iff, Bool.not_eq_true]

theorem Ref.same_self {p : Ref α} : p.same p = true := Ref.same_iff.mpr rfl
instance : BEq (Ref α) := ⟨Ref.same⟩
instance : LawfulBEq (Ref α) where
  eq_of_beq h := Ref.same_iff.mp h
  rfl := Ref.same_iff.mpr rfl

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
  -- Nil has one address, so slices with the same address are the same value.
  address : nil = true → id = 0 ∧ offset = 0

instance : Inhabited (Slice α) := ⟨⟨0, 0, 0, 0, true, by simp, by simp⟩⟩

def Slice.at (s : Slice α) (i : Nat) : Loc := (s.id, s.offset + i)

-- The element type of a slice is a label. The slice in
-- `type T struct { Kids []T }` can't name it, so it is a `Slice Unit`, and
-- each access gives the element type.
def Slice.as (β : Type) (s : Slice α) : Slice β := ⟨s.id, s.offset, s.size, s.capacity, s.nil, s.fits, s.address⟩

section
variable {s : Slice α}
@[simp] theorem Slice.as_id : (s.as β).id = s.id := rfl
@[simp] theorem Slice.as_offset : (s.as β).offset = s.offset := rfl
@[simp] theorem Slice.as_size : (s.as β).size = s.size := rfl
@[simp] theorem Slice.as_capacity : (s.as β).capacity = s.capacity := rfl
@[simp] theorem Slice.as_nil : (s.as β).nil = s.nil := rfl
@[simp] theorem Slice.as_at {i : Nat} : (s.as β).at i = s.at i := rfl
@[simp] theorem Slice.as_self : s.as α = s := rfl
@[simp] theorem Slice.as_as : (s.as β).as γ = s.as γ := rfl
end

instance : Mem (Slice α) where
  enc s := .slice s.id s.offset s.size s.capacity s.nil
  dec
    | .slice id offset size capacity nil =>
      if h : (size ≤ capacity ∧ capacity < wordLimit ∧ (nil = true → capacity = 0)) ∧
          (nil = true → id = 0 ∧ offset = 0)
      then ⟨id, offset, size, capacity, nil, h.1, h.2⟩ else default
    | _ => default
  dec_enc s := by
    cases s with
    | mk id offset size capacity nil fits address => exact (dif_pos ⟨fits, address⟩).trans rfl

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

-- The map in a new object. Its entries start empty.
def Dict.new (κ α : Type) (id : Nat) : Dict κ α := ⟨id, false⟩
def noEntries : World → Nat → Val := cells [.entries []]

-- A map whose values contain the type of the map, as for `Slice.as`.
def Dict.as (β : Type) (m : Dict κ α) : Dict κ β := ⟨m.id, m.nil⟩

section
variable {m : Dict κ α}
@[simp] theorem Dict.as_id : (m.as β).id = m.id := rfl
@[simp] theorem Dict.as_nil : (m.as β).nil = m.nil := rfl
@[simp] theorem Dict.as_at : (m.as β).at = m.at := rfl
@[simp] theorem Dict.as_self : m.as α = m := rfl
@[simp] theorem Dict.as_as : (m.as β).as γ = m.as γ := rfl
end

-- The entries a map holds in a world. A nil map has none.
def Dict.entries [Mem κ] [Mem α] (w : World) (m : Dict κ α) : List (κ × α) :=
  if m.nil then [] else match w.heap m.at with
    | .entries kv => kv.map fun p => (Mem.dec p.1, Mem.dec p.2)
    | _ => []

theorem Dict.entries_kept [Mem κ] [Mem α] {w v : World} {m : Dict κ α} (h : w.heap m.at = v.heap m.at) :
    m.entries w = m.entries v := by simp only [Dict.entries, h]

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
      simp [hNil hn], by
      intro hn
      have := s.address hn
      have := s.fits.2.2 hn
      omega⟩
  else .guard False s

def checkRegion (s : Slice α) (lo hi : Int) : Expr Bool :=
  .guard (0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity) true

-- The backing of `make`: every slot holds the zero value.
def zeros (α : Type) [Mem α] (z : α) : World → Nat → Val := fun _ _ => Mem.enc z

-- The backing of a slice literal: its elements in order.
def listed [Mem α] (z : α) (items : List α) : World → Nat → Val := fun _ i => Mem.enc (items.getD i z)

-- The descriptor of a fresh backing object. `make` checks the sizes and
-- the allocation budget.
def freshSlice (α : Type) (id limit : Nat) (n c : Int) : Expr (Slice α) :=
  if h : 0 ≤ n ∧ n ≤ c ∧ c.toNat ≤ limit ∧ c.toNat < wordLimit then
    .pure ⟨id, 0, n.toNat, c.toNat, false, by refine ⟨?_, h.2.2.2, fun h => nomatch h⟩; omega, nofun⟩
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

theorem Slice.same_iff {s t : Slice α} : s.same t = true ↔ s = t := by
  constructor
  · intro h
    simp only [Slice.same, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hNil, hAt⟩, hSize⟩, hCap⟩ := h
    have hs := s.address; have ht := t.address
    cases s; cases t
    simp only at hNil hAt hSize hCap hs ht
    subst hNil hSize hCap
    have : _ ∧ _ := hAt.elim (fun hn => ⟨(hs hn).1.trans (ht hn).1.symm, (hs hn).2.trans (ht hn).2.symm⟩) (fun h => h)
    simp only [this.1, this.2]
  · rintro rfl
    simp only [Slice.same, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.or_true]

theorem Slice.differ_iff {s t : Slice α} : s.same t = false ↔ ¬ s = t := by
  rw [← Slice.same_iff, Bool.not_eq_true]

theorem Dict.entries_update_as [Mem κ] [Mem β] [BEq κ] {w : World} {m : Dict κ α}
    {key : κ} {x : β} (h : m.nil = false) :
    (m.as β).entries (w.write m.at ((m.as β).update w key x)) =
      (key, x) :: ((m.as β).entries w).filter (fun p => !(p.1 == key)) :=
  Dict.entries_update (m := m.as β) h

-- A store to one key keeps what the map holds for another.
theorem Dict.find_other [BEq κ] [LawfulBEq κ] {l : List (κ × α)} {k key : κ} {x : α} (h : ¬k = key) :
    ((key, x) :: l.filter (fun p => !(p.1 == key))).find? (fun p => p.1 == k) = l.find? (fun p => p.1 == k) := by
  rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), List.find?_filter]
  show List.find? _ l = _
  congr 1
  funext p
  cases same : p.1 == k
  · simp
  · have : p.1 = k := by simpa using same
    simp [this, h]

-- What a lookup finds after a store, as a case distinction on the keys.
theorem Dict.find_store [BEq κ] [LawfulBEq κ] {l : List (κ × α)} {k key : κ} {x : α} :
    ((key, x) :: l.filter (fun p => !(p.1 == key))).find? (fun p => p.1 == k) =
      if (key == k) = true then some (key, x) else l.find? (fun p => p.1 == k) := by
  split <;> rename_i h
  · cases eq_of_beq h; simp
  · exact Dict.find_other (fun e => h (e ▸ beq_self_eq_true k))
-- The match of `lookup`, by its own name, so that `simp` finds it.
theorem Dict.found_ite {κ α : Type} {c : Prop} [Decidable c] {q : κ × α} {r : Option (κ × α)} {z : α} :
    lookup.match_1 (fun _ => α × Bool) (if c then some q else r) (fun p => (p.2, true)) (fun _ => (z, false)) =
      if c then (q.2, true)
      else lookup.match_1 (fun _ => α × Bool) r (fun p => (p.2, true)) (fun _ => (z, false)) := by
  by_cases h : c <;> simp [h]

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

-- What a string made from bytes says: its length and each byte.
theorem byteString_safe {w : World} {s : Slice (BitVec 8)} :
    safe (byteString w s) = ∀ i, i < s.size → 0 < w.own (s.at i) := by
  simp [byteString, safe]

theorem byteString_length {w : World} {s : Slice (BitVec 8)} : (eval (byteString w s)).length = s.size := by
  simp [byteString, eval]

theorem byteString_getD {w : World} {s : Slice (BitVec 8)} {i : Nat} {x : BitVec 8} (h : i < s.size) :
    (eval (byteString w s)).getD i x = Mem.dec (w.heap (s.at i)) := by
  simp [byteString, eval, List.getD, h]

theorem Slice.getD_contents [Mem α] {w : World} {s : Slice α} {i : Nat} {x : α} (h : i < s.size) :
    (s.contents w).getD i x = Mem.dec (w.heap (s.at i)) := by
  simp [List.getD, h]

theorem Slice.some_getD_contents [Mem α] {w : World} {s : Slice α} {x z : α} :
    (∃ i, i < s.size ∧ (s.contents w).getD i z = x) ↔
      ∃ i, i < s.size ∧ Mem.dec (w.heap (s.at i)) = x :=
  exists_congr fun _ => and_congr_right fun h => by rw [Slice.getD_contents h]

theorem Dict.get_value [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] {w : World} {m : Dict κ α} {k : κ} :
    (m.value w).get k = ((m.entries w).find? (fun p => p.1 == k)).map Prod.snd := rfl

@[simp] theorem Dict.entries_hold [Mem κ] [Mem α] {w : World} {q : Shares} {m : Dict κ α} :
    m.entries (w.hold q) = m.entries w := rfl

@[simp] theorem Dict.value_hold [Mem κ] [Mem α] [BEq κ] [LawfulBEq κ] {w : World} {q : Shares} {m : Dict κ α} :
    m.value (w.hold q) = m.value w := rfl

@[simp] theorem Slice.contents_hold [Mem α] {w : World} {q : Shares} {s : Slice α} :
    s.contents (w.hold q) = s.contents w := rfl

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
/-- A single field of an object. -/
def Ref.field (p : Ref α) (i : Nat) (l : Loc) : Prop := p.nil = false ∧ l = p.at i

def Slice.region (s : Slice α) (lo hi : Int) (l : Loc) : Prop :=
  s.nil = false ∧ l.1 = s.id ∧ s.offset + lo.toNat ≤ l.2 ∧ l.2 < s.offset + hi.toNat

-- The location of a visible element. Forming it checks the bounds; the
-- store checks the share.
@[simp] theorem Slice.as_region {s : Slice α} : (s.as β).region = s.region := rfl
@[simp] theorem Dict.as_region {m : Dict κ α} : (m.as β).region = m.region := rfl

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

-- The contract for a call that must also make the measure smaller.
def Contract.below (c : Contract A B) (m : World → A → Expr Int) (bound : Int) : Contract A B :=
  { c with pre := fun w a => .bind (c.pre w a) fun ok => .branch ok (.bind (m w a) fun n => .test (0 ≤ n ∧ n < bound)) (.pure false) }

def Meets (o : Calls) (id : Nat) (c : Contract A B) :=
  ∀ w q a, Part q → w.valid → (c.needs w a).Is q w.own → claim (c.pre w a) →
    ∃ r w' back, o A B id w a = some (r, w') ∧ Returns c q w a r w' back

/-! ## Commands

A function body is a command over its Go variables `σ`, a structure with one
field per variable. Each Go statement becomes one command. Values that have no
name in Go, such as the result of a nested call, are bound by the command that
computes them. -/

inductive Cmd : Type → Type → Type 1 where
  | reject {σ R} : Cmd σ R
  | skip {σ R} : Cmd σ R
  -- Compute the variables after an assignment.
  | assign {σ R} (e : World → σ → Expr σ) : Cmd σ R
  | seq {σ R} (a b : Cmd σ R) : Cmd σ R
  | bind {σ R τ} (e : World → σ → Expr τ) (k : τ → Cmd σ R) : Cmd σ R
  | branch {σ R} (e : World → σ → Expr Bool) (yes no : Cmd σ R) : Cmd σ R
  -- Write one location. The checker asks for the full share.
  | store {σ R} (l : World → σ → Expr Loc) (v : World → σ → Expr Val) : Cmd σ R
  -- Allocate a fresh object and pass its identity on.
  | alloc {σ R} (init : World → σ → Nat → Val) (k : Nat → Cmd σ R) : Cmd σ R
  | call {σ R A B} (id : Nat) (spec : Contract A B) (args : World → σ → Expr A)
      (k : B → Cmd σ R) : Cmd σ R
  -- Run a function body with its own variables. Tests link callees this way.
  | inline {σ R A B τ} (args : World → σ → Expr A) (vars : A → τ) (body : World → A → Cmd τ B)
      (k : B → Cmd σ R) : Cmd σ R
  -- `post` runs after each iteration, also after `cont`. `holds` are the
  -- permissions of the invariant besides the borrowed ones.
  | loop {σ R} (test inv : World → σ → Expr Bool) (holds : World → σ → Access)
      (measure : World → σ → Expr Int) (body post : Cmd σ R) : Cmd σ R
  -- An `assert` of the contract. It goes on only if `e` holds and the function
  -- has the permissions `holds`, if there are any. `id` counts the asserts.
  | check {σ R} (id : Nat) (e : World → σ → Expr Bool) (holds : Option (World → σ → Access)) : Cmd σ R
  | brk {σ R} : Cmd σ R
  | cont {σ R} : Cmd σ R
  | ret {σ R} (e : World → σ → Expr R) : Cmd σ R

-- How a command ends. Only `next` continues with the following one.
inductive End (R : Type) where
  | next | brk | cont | ret (r : R)

structure Program (A B : Type) where
  spec : Contract A B
  Vars : Type
  vars : A → Vars
  -- The body receives the entry world and the arguments as ghost values.
  -- Only loop invariants read them, to state old contents.
  body : World → A → Cmd Vars B
  -- What the proof assumes about each callee. A recursive call has the contract
  -- `spec.below` for the measure at entry, so this depends on the arguments.
  deps : World → A → Calls → Prop := fun _ _ _ => True
  -- Presentation metadata only; execution and total correctness ignore it.
  argNames : List String := []
  -- The Go name of each callee by call identity, for naming its conditions.
  helperNames : List String := []

-- `Runs o c w s e w' s'`: started with world `w` and variables `s`, the
-- command ends as `e`. A store needs the full share at its location. A call
-- runs the callee with the lent shares only and continues with what was kept
-- and what came back. A command that fails, diverges or meets a false `check`
-- doesn't run, so total correctness includes every `check` on the way.
inductive Runs (o : Calls) : {σ R : Type} → Cmd σ R → World → σ → End R → World → σ → Prop where
  | skip : Runs o .skip w s .next w s
  | assign : safe (e w s) → Runs o (.assign e) w s .next w (eval (e w s))
  | seq : Runs o a w s .next w' s' → Runs o b w' s' r w'' s'' → Runs o (.seq a b) w s r w'' s''
  | stop : Runs o a w s r w' s' → r ≠ .next → Runs o (.seq a b) w s r w' s'
  | bind : safe (e w s) → Runs o (k (eval (e w s))) w s r w' s' → Runs o (.bind e k) w s r w' s'
  | yes : claim (e w s) → Runs o a w s r w' s' → Runs o (.branch e a b) w s r w' s'
  | no : safe (e w s) → eval (e w s) = false → Runs o b w s r w' s' →
      Runs o (.branch e a b) w s r w' s'
  | store : safe (l w s) → safe (v w s) → w.full (eval (l w s)) →
      Runs o (.store l v) w s .next (w.write (eval (l w s)) (eval (v w s))) s
  | alloc : Runs o (k w.next) (w.alloc (init w s)) s r w' s' → Runs o (.alloc init k) w s r w' s'
  | call : safe (a w s) → Lends w lent →
      o _ _ callee (w.hold lent) (eval (a w s)) = some (x, w') → Lends w' back →
      Runs o (k x) (w'.hold (settle w.own lent back)) s r w'' s'' →
      Runs o (.call callee c a k) w s r w'' s''
  | inline : safe (a w s) → Runs o (body w (eval (a w s))) w (vars (eval (a w s))) (.ret x) w' t →
      Runs o (k x) w' s r w'' s'' → Runs o (.inline a vars body k) w s r w'' s''
  | exit : safe (t w s) → eval (t w s) = false → Runs o (.loop t i h m b p) w s .next w s
  | again : claim (t w s) → Runs o b w s r₁ w₁ s₁ → r₁ = .next ∨ r₁ = .cont →
      Runs o p w₁ s₁ .next w₂ s₂ → Runs o (.loop t i h m b p) w₂ s₂ r w' s' →
      Runs o (.loop t i h m b p) w s r w' s'
  | leave : claim (t w s) → Runs o b w s .brk w' s' → Runs o (.loop t i h m b p) w s .next w' s'
  | returned : claim (t w s) → Runs o b w s (.ret x) w' s' →
      Runs o (.loop t i h m b p) w s (.ret x) w' s'
  | check : claim (e w s) → (∀ a, holds = some a → (a w s).Lent w) →
      Runs o (.check n e holds) w s .next w s
  | brk : Runs o .brk w s .brk w s
  | cont : Runs o .cont w s .cont w s
  | ret : safe (e w s) → Runs o (.ret e) w s (.ret (eval (e w s))) w s

-- The semantic statement mentions no verification conditions. For every
-- valid world with exactly the permissions of the contract, the precondition
-- is safe, and when it holds the body returns, meets the postcondition and
-- has the permissions to return.
def TotalCorrect (p : Program A B) :=
  ∀ w q a o, Part q → w.valid → (p.spec.needs w a).Is q w.own → p.deps w a o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      ∃ r w' s' back, Runs o (p.body w a) w (p.vars a) (.ret r) w' s' ∧
        Returns p.spec q w a r w' back)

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

-- What a caller has after a call returns `gives` to it, which includes the
-- borrows as the call leaves them. `needs` is what the call was lent: a
-- location that existed before can only come from there.
structure Gains (q : Shares) (needs gives : Access) (w w' : World) : Prop where
  full : ∀ l, gives.writes l → w'.full l
  pos : ∀ l, gives.reads l → 0 < w'.own l
  part : ∀ l, gives.reads l → (needs.reads l → q l ≤ w.own l) → q l ≤ w'.own l
  source : ∀ l, gives.any l → w.next ≤ l.1 ∨ needs.any l

def Inv (i : Expr Bool) (m : Expr Int) := claim i ∧ safe m ∧ 0 ≤ eval m

-- What follows a command: how it ended, where shares may differ from the
-- entry, the world and the variables.
abbrev Post (σ R : Type) := End R → (Loc → Prop) → World → σ → Prop

-- What an iteration establishes for the next one.
structure Next (x : Scope) (inv : World → σ → Expr Bool) (holds : World → σ → Access)
    (measure : World → σ → Expr Int) (keep : World → σ → Prop) (bound : Int)
    (d : Loc → Prop) (w : World) (s : σ) : Prop where
  keep : keep w s
  inv : Inv (inv w s) (measure w s)
  has : x.Has d w (holds w s)
  decreases : eval (measure w s) < bound

-- `d` covers every location whose share may differ from the entry.
def vc (o : Calls) (x : Scope) : {σ R : Type} →
    Cmd σ R → (Loc → Prop) → World → σ → Post σ R → Prop
  | _, _, .reject, _, _, _, _ => False
  | _, _, .skip, d, w, s, q => q .next d w s
  | _, _, .assign e, d, w, s, q => safe (e w s) ∧ q .next d w (eval (e w s))
  | _, _, .seq a b, d, w, s, q => vc o x a d w s fun r d w s => match r with
      | .next => vc o x b d w s q
      | r => q r d w s
  | _, _, .bind e k, d, w, s, q => safe (e w s) ∧ vc o x (k (eval (e w s))) d w s q
  | _, _, .branch e a b, d, w, s, q => safe (e w s) ∧
      (eval (e w s) = true → vc o x a d w s q) ∧ (eval (e w s) = false → vc o x b d w s q)
  | _, _, .store l v, d, w, s, q => safe (l w s) ∧ safe (v w s) ∧ w.full (eval (l w s)) ∧
      q .next d (w.write (eval (l w s)) (eval (v w s))) s
  | _, _, .alloc init k, d, w, s, q => vc o x (k w.next) d (w.alloc (init w s)) s q
  | _, _, .call id c a k, d, w, s, q => safe (a w s) ∧ Meets o id c ∧
      (c.needs w (eval (a w s))).Lent w ∧
      (∀ lent, (c.needs w (eval (a w s))).Permits lent → claim (c.pre (w.hold lent) (eval (a w s)))) ∧
      ∀ r w' lent back, claim (c.post (w.hold lent) (eval (a w s)) r (w'.hold back)) →
        (c.returns w (eval (a w s)) r w').apart →
        Gains x.part (c.needs w (eval (a w s))) (c.returns w (eval (a w s)) r w') w w' →
        Frame (c.needs w (eval (a w s))).writes (c.moved w (eval (a w s)) w') w w' → w'.valid →
        vc o x (k r) (fun l => d l ∨ c.moved w (eval (a w s)) w' l) w' s q
  | _, _, .inline a vars body k, d, w, s, q => safe (a w s) ∧
      vc o x (body w (eval (a w s))) d w (vars (eval (a w s))) fun r d w _ => match r with
        | .ret r => vc o x (k r) d w s q
        | _ => False
  -- The proof chooses `keep`, a fact that every iteration preserves, such as
  -- the values of the variables that the loop leaves alone.
  | σ, _, .loop t i h m b p, d, w, s, q => ∃ keep : World → σ → Prop, keep w s ∧
      Inv (i w s) (m w s) ∧ x.Has d w (h w s) ∧
      ∀ w' s', keep w' s' → Frame x.needs.writes (x.moved w') x.start w' → w'.valid →
        ((x.keeps w'.seen).both (h w' s')).Held x.part w' → Inv (i w' s') (m w' s') →
        safe (t w' s') ∧
        (eval (t w' s') = true → vc o x b (x.moved w') w' s' fun r d w'' s'' => match r with
          | .brk => q .next d w'' s''
          | .ret r => q (.ret r) d w'' s''
          | _ => vc o x p d w'' s'' fun r d w'' s'' =>
              r = .next ∧ Next x i h m keep (eval (m w' s')) d w'' s'') ∧
        (eval (t w' s') = false → q .next (x.moved w') w' s')
  | _, _, .check _ e holds, d, w, s, q => claim (e w s) ∧ (∀ a, holds = some a → (a w s).Lent w) ∧ q .next d w s
  | _, _, .brk, d, w, s, q => q .brk d w s
  | _, _, .cont, d, w, s, q => q .cont d w s
  | _, _, .ret e, d, w, s, q => safe (e w s) ∧ q (.ret (eval (e w s))) d w s

/-! ## Statements of Go -/

-- `x = e`: compute a value and change some variables.
def Cmd.set (e : World → σ → Expr τ) (f : σ → τ → σ) : Cmd σ R :=
  .assign fun w s => .bind (e w s) fun v => .pure (f s v)

-- `for i, x := range xs`: a hidden counter goes from zero to the length that
-- the slice had before the loop.
def Cmd.range (size : Nat) (count : σ → Nat) (next : σ → σ) (inv : World → σ → Expr Bool)
    (holds : World → σ → Access) (body : Cmd σ R) : Cmd σ R :=
  .loop (fun _ s => .pure (decide (count s < size)))
    (fun w s => GV.both (.pure (decide (count s ≤ size))) (inv w s)) holds
    (fun _ s => .pure ((size : Int) - count s)) body (.assign fun _ s => .pure (next s))

/-! ## Append

`append(s, x)` writes in place when the backing has room after the
visible prefix, and otherwise copies the prefix into a fresh backing whose
capacity the runtime chooses. Like the old model, it reads every visible
element and needs the full share of the slot it writes in place. -/

def Slice.extend (s : Slice α) (h : s.size < s.capacity) : Slice α :=
  ⟨s.id, s.offset, s.size + 1, s.capacity, false, by
    obtain ⟨_, hLimit, _⟩ := s.fits
    exact ⟨h, hLimit, fun h => nomatch h⟩, nofun⟩

def appendCheck (w : World) (limit : Nat) (s : Slice α) : Expr Unit :=
  .guard ((∀ i, i < s.size → 0 < w.own (s.at i)) ∧ (s.size < s.capacity → w.full (s.at s.size)) ∧
    (s.capacity ≤ s.size → s.size + 1 ≤ limit) ∧ s.size + 1 < wordLimit) ()

-- The runtime's capacity for a grown backing, at least the new length.
def grown (w : World) (layout : Nat) (s : Slice α) : Nat :=
  min (wordLimit - 1) (max (s.size + 1) (w.growth layout (s.size + 1)))

-- The prefix, then the new element, then zero values.
def copied [Mem α] (s : Slice α) (x zero : α) (w : World) (i : Nat) : Val :=
  if i < s.size then w.heap (s.at i) else if i = s.size then Mem.enc x else Mem.enc zero

def appendCmd [Mem α] (layout limit : Nat) (zero : α) (s : Slice α) (x : α) (k : Slice α → Cmd σ R) :
    Cmd σ R :=
  .bind (fun w _ => appendCheck w limit s) fun _ =>
    if h : s.size < s.capacity then
      .seq (.store (fun _ _ => .pure (s.at s.size)) (fun _ _ => .pure (Mem.enc x))) (k (s.extend h))
    else
      .bind (fun w _ => .bind (.growth layout (s.size + 1) (w.growth layout (s.size + 1)))
        (fun _ => .pure (grown w layout s))) fun cap =>
        .alloc (fun w _ => copied s x zero w) fun id =>
          .bind (fun _ _ => freshSlice α id wordLimit (s.size + 1 : Nat) (cap : Nat)) k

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

theorem valid_write {w : World} {l : Loc} {v : Val} (h : w.valid) : (w.write l v).valid := h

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
    (hr : Returns c (lentPart q w) (w.hold (amount (c.needs w a) (lentPart q w))) a r w' back)
    {l : Loc} (old : l.1 < w.next) :
    back l ≤ amount (c.needs w a) (lentPart q w) l := by
  have h1 := (hr.1.2.2 l old).1; have h2 := (hr.2.2.1 l).2
  simp only [World.hold] at h1; grind

theorem call_gains {c : Contract A B} {q : Shares} {w w' : World} {a : A} {r : B} {back : Shares}
    (hq : Part q) (hv0 : w.valid) (hl : (c.needs w a).Lent w)
    (hr : Returns c (lentPart q w) (w.hold (amount (c.needs w a) (lentPart q w))) a r w' back) :
    Gains q (c.needs w a) (c.returns w a r w') w
      (w'.hold (settle w.own (amount (c.needs w a) (lentPart q w)) back)) := by
  have hm := lends_amount hq hv0 hl
  have hv := valid_call hv0 hm hr.1 hr.2.1 hr.2.2.1
  have hp := lentPart_part (w := w) hq
  have pos : ∀ l, (c.returns w a r w').any l → 0 < back l := fun l h => by
    have hb := hr.2.2.2.1.2 l; have := hp l
    by_cases hw : (c.returns w a r w').writes l
    · have := hb.1 hw; grind
    · rcases h with h | h
      · have := hb.2.1 hw h; grind
      · exact absurd h hw
  refine ⟨fun l h => ?_, fun l h => ?_, fun l h hn => ?_, fun l h => ?_⟩
  · have := (hr.2.2.2.1.2 l).1 h; have := hm l; have := (hv l).2.1
    simp only [World.full, World.hold, settle] at *; grind
  · have := pos l (Or.inl h); have := hm l
    simp only [World.hold, settle]; grind
  · have hb := hr.2.2.2.1.2 l; have h2 := hm l; have h3 := hq l; have h4 := hp l
    have hback : lentPart q w l ≤ back l := by
      by_cases hw : (c.returns w a r w').writes l
      · have := hb.1 hw; grind
      · have := hb.2.1 hw h; grind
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
        · have := call_shares hr old; grind
        · have z := (hv0 l).2.2 (Nat.le_of_not_lt old)
          have e' : lentPart q w l = q l := by unfold lentPart; split <;> grind
          grind
  · by_cases old : l.1 < w.next
    · refine Or.inr ?_
      have h1 := call_shares hr old; have h2 := pos l h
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
    have h1 := call_shares hr old; have h2 := hp l; have h3 := (hr.2.2.1 l).1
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

-- What holds after a command that `vc` accepts.
def Reached (o : Calls) (x : Scope) (c : Cmd σ R) (w : World) (s : σ) (q : Post σ R) : Prop :=
  ∃ r d w' s', Runs o c w s r w' s' ∧ Evolves x.start w' ∧ Frame x.needs.writes d x.start w' ∧
    w'.valid ∧ q r d w' s'

theorem sound (o : Calls) (x : Scope) (hx : x.Entry) (c : Cmd σ R) :
    ∀ (d : Loc → Prop) (w : World) (s : σ) (q : Post σ R), Evolves x.start w →
      Frame x.needs.writes d x.start w → w.valid → vc o x c d w s q → Reached o x c w s q := by
  induction c with
  | reject => exact fun _ _ _ _ _ _ _ h => False.elim h
  | skip => exact fun d w s _ hE hF hV h => ⟨_, d, w, s, .skip, hE, hF, hV, h⟩
  | assign e => exact fun d w s _ hE hF hV h => ⟨_, d, w, _, .assign h.1, hE, hF, hV, h.2⟩
  | check id e holds => exact fun d w s _ hE hF hV h => ⟨_, d, w, s, .check h.1 h.2.1, hE, hF, hV, h.2.2⟩
  | brk => exact fun d w s _ hE hF hV h => ⟨_, d, w, s, .brk, hE, hF, hV, h⟩
  | cont => exact fun d w s _ hE hF hV h => ⟨_, d, w, s, .cont, hE, hF, hV, h⟩
  | ret e => exact fun d w s _ hE hF hV h => ⟨_, d, w, s, .ret h.1, hE, hF, hV, h.2⟩
  | seq a b iha ihb =>
    intro d w s q hE hF hV h
    obtain ⟨r, d, w, s, ha, hE, hF, hV, hQ⟩ := iha _ _ _ _ hE hF hV h
    cases r with
    | next =>
      obtain ⟨r, d, w, s, hb, rest⟩ := ihb _ _ _ _ hE hF hV hQ
      exact ⟨r, d, w, s, .seq ha hb, rest⟩
    | _ => exact ⟨_, d, w, s, .stop ha (by simp), hE, hF, hV, hQ⟩
  | bind e k ih =>
    intro d w s q hE hF hV h
    obtain ⟨r, d, w', s', hr, rest⟩ := ih _ _ _ _ _ hE hF hV h.2
    exact ⟨r, d, w', s', .bind h.1 hr, rest⟩
  | branch e yes no ihYes ihNo =>
    intro d w s q hE hF hV ⟨hSafe, hYes, hNo⟩
    cases hGuard : eval (e w s) with
    | true =>
      obtain ⟨r, d, w', s', hr, rest⟩ := ihYes _ _ _ _ hE hF hV (hYes hGuard)
      exact ⟨r, d, w', s', .yes ⟨hSafe, hGuard⟩ hr, rest⟩
    | false =>
      obtain ⟨r, d, w', s', hr, rest⟩ := ihNo _ _ _ _ hE hF hV (hNo hGuard)
      exact ⟨r, d, w', s', .no hSafe hGuard hr, rest⟩
  | store l v =>
    intro d w s q hE hF hV ⟨hL, hE', hFull, hQ⟩
    have hW := hE.trans (evolves_write (eval (v w s)) hFull)
    exact ⟨_, d, _, s, .store hL hE' hFull, hW,
      ⟨hF.1, hF.2.1, fun y hy => ⟨(hF.2.2 y hy).1, x.heap hx hW hy⟩⟩, hV, hQ⟩
  | alloc init k ih =>
    intro d w s q hE hF hV h
    have hW := hE.trans (evolves_alloc (w := w) (init w s))
    have hF' : Frame x.needs.writes d x.start (w.alloc (init w s)) := by
      refine ⟨hW.1, hW.2.1, fun y hy => ⟨fun hd => ?_, x.heap hx hW hy⟩⟩
      have : y.1 ≠ w.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hE.1)
      simp only [World.alloc, if_neg this]; exact (hF.2.2 y hy).1 hd
    obtain ⟨r, d, w', s', hr, rest⟩ := ih w.next d _ s q hW hF' (valid_alloc _ hV) h
    exact ⟨r, d, w', s', .alloc hr, rest⟩
  | call id spec args k ih =>
    intro d w s q hE hF hV ⟨hSafe, hMeets, hLent, hPre, hRest⟩
    have hm := lends_amount hx.1 hV hLent
    have hp := lentPart_part (w := w) hx.1
    obtain ⟨y, w', back, hRun, hRet⟩ := hMeets (w.hold _) _ _ hp (valid_hold hV hm)
      (amount_is hLent.1) (hPre _ (lent_permits hp))
    have hW := hE.trans (evolves_call hm hRet.1 hRet.2.2.1)
    have hC := call_frame hx.1 hV hLent hRet
    have gains := call_gains hx.1 hV hLent hRet
    have hV' := valid_call hV hm hRet.1 hRet.2.1 hRet.2.2.1
    let w₁ := w'.hold (settle w.own (amount (spec.needs w (eval (args w s))) (lentPart x.part w)) back)
    have hF' : Frame x.needs.writes (fun l => d l ∨ spec.moved w (eval (args w s)) w₁ l) x.start w₁ := by
      refine ⟨hW.1, hW.2.1, fun z hz => ⟨fun hd => ?_, x.heap hx hW hz⟩⟩
      rw [not_or] at hd
      exact ((hC.2.2 z (Nat.lt_of_lt_of_le hz hE.1)).1 hd.2).trans ((hF.2.2 z hz).1 hd.1)
    obtain ⟨r, d, w'', s', hr, rest⟩ := ih y _ _ s q hW hF' hV'
      (hRest y _ _ back hRet.2.2.2.2 hRet.2.2.2.1.1 gains hC hV')
    exact ⟨r, d, w'', s', .call hSafe hm hRun hRet.2.2.1 hr, rest⟩
  | inline args vars body k ihBody ih =>
    intro d w s q hE hF hV h
    simp only [vc] at h
    obtain ⟨hSafe, h⟩ := h
    obtain ⟨r, d, w', t, hb, hE, hF, hV, hQ⟩ := ihBody _ _ _ _ _ _ hE hF hV h
    cases r with
    | ret r =>
      obtain ⟨r, d, w'', s', hr, rest⟩ := ih _ _ _ _ _ hE hF hV hQ
      exact ⟨r, d, w'', s', .inline hSafe hb hr, rest⟩
    | _ => exact False.elim hQ
  | loop test inv holds measure body post ihBody ihPost =>
    intro d w s q hE hF hV ⟨keep, hKeep, hInv, hHas, hStep⟩
    have hTerminates : ∀ bound : Nat, ∀ w s, Evolves x.start w → w.valid → keep w s →
        ((x.keeps w.seen).both (holds w s)).Held x.part w → Inv (inv w s) (measure w s) →
        (eval (measure w s)).toNat = bound →
        Reached o x (.loop test inv holds measure body post) w s q := by
      intro bound
      induction bound using Nat.strongRecOn with
      | ind bound ihSmaller =>
        intro w s hE hV hKeep hHeld hInv hBound
        have hF := x.frame hx hE hV hHeld
        obtain ⟨hSafe, hEnter, hLeave⟩ := hStep w s hKeep hF hV hHeld hInv
        cases hGuard : eval (test w s) with
        | false => exact ⟨_, _, w, s, .exit hSafe hGuard, hE, hF, hV, hLeave hGuard⟩
        | true =>
          obtain ⟨r, d, w₁, s₁, hb, hE₁, hF₁, hV₁, hQ⟩ := ihBody _ _ _ _ hE hF hV (hEnter hGuard)
          have next : ∀ {r}, r = .next ∨ r = .cont → Runs o body w s r w₁ s₁ →
              vc o x post d w₁ s₁ (fun r d w'' s'' =>
                r = .next ∧ Next x inv holds measure keep (eval (measure w s)) d w'' s'') →
              Reached o x (.loop test inv holds measure body post) w s q := by
            intro r hr hb hQ
            obtain ⟨r', d, w₂, s₂, hp, hE₂, hF₂, hV₂, rfl, hN⟩ := ihPost _ _ _ _ hE₁ hF₁ hV₁ hQ
            have := hN.inv.2.2; have := hInv.2.2; have := hN.decreases
            obtain ⟨r', d', w', s', hl, rest⟩ := ihSmaller _ (by omega) w₂ s₂ hE₂ hV₂ hN.keep
              (hN.has hF₂ hV₂) hN.inv rfl
            exact ⟨r', d', w', s', .again ⟨hSafe, hGuard⟩ hb hr hp hl, rest⟩
          cases r with
          | next => exact next (.inl rfl) hb hQ
          | cont => exact next (.inr rfl) hb hQ
          | brk => exact ⟨_, d, w₁, s₁, .leave ⟨hSafe, hGuard⟩ hb, hE₁, hF₁, hV₁, hQ⟩
          | ret r => exact ⟨_, d, w₁, s₁, .returned ⟨hSafe, hGuard⟩ hb, hE₁, hF₁, hV₁, hQ⟩
    exact hTerminates _ w s hE hV hKeep (hHas hF hV) hInv rfl

-- What a function has to show when it returns.
structure Exit (c : Contract A B) (x : Scope) (a : A) (r : B) (d : Loc → Prop) (w : World) : Prop where
  has : x.Has d w (c.gives x.start.seen a r w.seen)
  post : ∀ back, (c.returns x.start a r w).Permits back → claim (c.post x.start a r (w.hold back))

def Contract.scope (c : Contract A B) (q : Shares) (w : World) (a : A) : Scope :=
  ⟨q, w, fun w' => c.keeps w' a, c.takes w.seen a⟩

-- The facts about the entry, in the form that proofs use.
structure Start (c : Contract A B) (q : Shares) (w : World) (a : A) : Prop where
  part : Part q
  valid : w.valid
  apart : (c.needs w a).apart
  writes : ∀ l, (c.needs w a).writes l → w.full l
  reads : ∀ l, (c.needs w a).reads l → q l ≤ w.own l

-- The driver proves this premise. TotalCorrect itself never mentions vc.
theorem total (p : Program A B)
    (h : ∀ w q a o, Start p.spec q w a → p.deps w a o →
      safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
        vc o (p.spec.scope q w a) (p.body w a) (fun _ => False) w (p.vars a) fun r d w' _ =>
          match r with
          | .ret r => Exit p.spec (p.spec.scope q w a) a r d w'
          | _ => False)) :
    TotalCorrect p := by
  intro w q a o hq hV hIs hDeps
  have start : Start p.spec q w a := ⟨hq, hV, hIs.1, fun l hl => (hIs.2 l).1 hl, fun l hl => by
    have h1 := hIs.2 l; have h2 := hq l
    by_cases hw : (p.spec.needs w a).writes l
    · have := h1.1 hw; grind
    · have := h1.2.1 hw hl; grind⟩
  obtain ⟨hSafe, hBody⟩ := h w q a o start hDeps
  refine ⟨hSafe, fun hPre => ?_⟩
  obtain ⟨r, d, w', s', hr, hE, hF, hV', hQ⟩ := sound o (p.spec.scope q w a) ⟨hq, hV, hIs⟩ (p.body w a)
    _ w (p.vars a) _ (Evolves.refl w) ⟨Nat.le_refl _, rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩ hV
    (hBody hPre)
  cases r with
  | ret r =>
    have held := hQ.has hF hV'
    refine ⟨r, w', s', amount (p.spec.returns w a r w') q, hr, hE, hV', fun l => ?_, amount_is held.1,
      hQ.post _ (lent_permits hq)⟩
    have h1 := hV' l; have h2 := hq l; have h3 := held.2.1 l; have h4 := held.2.2 l
    unfold amount; split
    · rename_i hl; have := h3 hl; unfold World.full at this; grind
    · split
      · rename_i hl; have := h4 hl
        exact ⟨by grind, this⟩
      · exact ⟨by grind, h1.1⟩
  | _ => exact False.elim hQ

-- Why a function may use its own contract: each call makes the measure smaller,
-- so the calls end. `o` answers the calls of `p` with what its body returns.
theorem recursive (p : Program A B) (id : Nat) (m : World → A → Expr Int) (o : Calls)
    (deps : ∀ w a, Meets o id (p.spec.below m (eval (m w a))) → p.deps w a o)
    (same : ∀ w a r w' s', Runs o (p.body w a) w (p.vars a) (.ret r) w' s' → o A B id w a = some (r, w'))
    (h : TotalCorrect p) : Meets o id p.spec := by
  suffices all : ∀ (n : Nat) w q a, (eval (m w a)).toNat < n → Part q → w.valid → (p.spec.needs w a).Is q w.own →
      claim (p.spec.pre w a) → ∃ r w' back, o A B id w a = some (r, w') ∧ Returns p.spec q w a r w' back from
    fun w q a => all _ w q a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro w q a hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro w q a hn part valid needs pre
    have less : Meets o id (p.spec.below m (eval (m w a))) := by
      intro w₂ q₂ a₂ part₂ valid₂ needs₂ pre₂
      have parts : claim (p.spec.pre w₂ a₂) ∧ 0 ≤ eval (m w₂ a₂) ∧ eval (m w₂ a₂) < eval (m w a) := by
        simp only [Contract.below, claim, safe, eval] at pre₂ ⊢
        cases ok : eval (p.spec.pre w₂ a₂) <;> simp_all
      obtain ⟨r, w', back, run, returns⟩ := ih w₂ q₂ a₂ (by omega) part₂ valid₂ needs₂ parts.1
      exact ⟨r, w', back, run, returns⟩
    obtain ⟨r, w', s', back, run, returns⟩ := (h w q a o part valid needs (deps w a less)).2 pre.2
    exact ⟨r, w', back, same _ _ _ _ _ run, returns⟩

/-! ## Facts for proofs

Lemmas about references, worlds and frames that the tactics below apply. -/


/-! ### Ownership

A proof often needs that an object is new: it was allocated after `w` and all
its locations are held. Contracts don't mention these predicates. The tactics
derive them from allocations and from the permissions that a call gives. -/

-- The whole backing up to the capacity is new since `w` and held in `w'`.
-- Without a capacity there is nothing to hold.
def Slice.owned (w w' : World) (s : Slice α) : Prop :=
  s.capacity = 0 ∨ (w.next ≤ s.id ∧ ∀ i, i < s.capacity → w'.full (s.at i))

def Ref.owned (w w' : World) (p : Ref α) : Prop :=
  p.nil = true ∨ (w.next ≤ p.id ∧ ∀ i, w'.full (p.at i))

-- The worlds in which contracts are evaluated have the memory of others.
@[simp] theorem World.hold_heap (w : World) (m : Shares) : (w.hold m).heap = w.heap := rfl
@[simp] theorem World.hold_own (w : World) (m : Shares) : (w.hold m).own = m := rfl
@[simp] theorem World.hold_next (w : World) (m : Shares) : (w.hold m).next = w.next := rfl
@[simp] theorem World.seen_heap (w : World) : w.seen.heap = w.heap := rfl
@[simp] theorem World.seen_own (w : World) : w.seen.own = fun _ => 1 := rfl
@[simp] theorem World.seen_next (w : World) : w.seen.next = w.next := rfl
theorem one_pos : ((0 : Rat) < 1) = True := eq_true (by grind)

theorem Slice.reads_whole {s : Slice α} {w : World}
    (h : ∀ l, Slice.region s 0 s.size l → 0 < w.own l) : ∀ i, i < s.size → 0 < w.own (s.at i) := by
  intro i hi
  have hNil : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; have := s.fits.1; omega
  exact h _ ⟨hNil, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩

-- The same for a whole-slice write borrow.
theorem Slice.writes_whole {s : Slice α} {w : World}
    (h : ∀ l, Slice.region s 0 s.size l → w.full l) : ∀ i, i < s.size → w.full (s.at i) := by
  intro i hi
  have hNil : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; have := s.fits.1; omega
  exact h _ ⟨hNil, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩

-- A pointer borrow lends every slot of the pointed-to object.
theorem Ref.reads_slots {p : Ref α} {w : World}
    (h : ∀ l, Ref.region p l → 0 < w.own l) : p.nil = false → ∀ i, 0 < w.own (p.at i) :=
  fun hn _ => h _ ⟨hn, rfl⟩

theorem Ref.writes_slots {p : Ref α} {w : World}
    (h : ∀ l, Ref.region p l → w.full l) : p.nil = false → ∀ i, w.full (p.at i) :=
  fun hn _ => h _ ⟨hn, rfl⟩

theorem Ref.region_elim {p : Ref α} {l : Loc} (h : Ref.region p l) :
    ∃ j, l = p.at j ∧ p.nil = false := by
  obtain ⟨hn, hId⟩ := h
  exact ⟨l.2, by cases l; simp_all [Ref.at], hn⟩

theorem Ref.exists_of_share {p : Ref α} {w : World} (hValid : w.valid)
    (h : p.nil = false → ∀ i, 0 < w.own (p.at i)) (hn : p.nil = false) : p.id < w.next :=
  World.held hValid (h hn 0)

@[simp] theorem Ref.region_at {p : Ref α} {i : Nat} : Ref.region p (p.at i) ↔ p.nil = false := by
  simp [Ref.region, Ref.at]
theorem Ref.region_pair {p : Ref α} {a b : Nat} : Ref.region p (a, b) ↔ p.nil = false ∧ a = p.id := Iff.rfl
theorem Ref.field_at {p : Ref α} {i j : Nat} : Ref.field p i (p.at j) ↔ p.nil = false ∧ j = i := by
  simp [Ref.field, Ref.at]
/-- A field by its object and position, as `Ref.region` states an object. -/
theorem Ref.field_iff {p : Ref α} {i : Nat} {l : Loc} :
    Ref.field p i l ↔ p.nil = false ∧ l.1 = p.id ∧ l.2 = i := by
  simp only [Ref.field, Ref.at, Prod.ext_iff]
theorem Ref.field_elim {p : Ref α} {i : Nat} {l : Loc} (h : Ref.field p i l) :
    l = p.at i ∧ p.nil = false := ⟨h.2, h.1⟩
theorem Ref.field_pair {p : Ref α} {i a b : Nat} : Ref.field p i (a, b) ↔ p.nil = false ∧ a = p.id ∧ b = i := by
  simp [Ref.field, Ref.at]

-- A map borrow lends the map's one location, and a nil map needs none.
theorem Dict.reads_at {m : Dict κ α} {P : Loc → Prop}
    (h : ∀ l, Dict.region m l → P l) : m.nil = false → P m.at :=
  fun hn => h _ ⟨hn, rfl⟩

-- The location of a map by its object and position, as `Ref.field_iff` does.
theorem Dict.region_iff {m : Dict κ α} {l : Loc} : m.region l ↔ m.nil = false ∧ l.1 = m.id ∧ l.2 = 0 := by
  simp only [Dict.region, Dict.at, Prod.ext_iff]
theorem Dict.region_elim {m : Dict κ α} {l : Loc} (h : Dict.region m l) :
    l = m.at ∧ m.nil = false := ⟨h.2, h.1⟩

theorem Dict.nil_or {m : Dict κ α} {P : Prop} (h : m.nil = false → P) : m.nil = true ∨ P := by
  cases hn : m.nil
  · exact .inr (h hn)
  · exact .inl rfl

@[simp] theorem Ref.at_fst {p : Ref α} {i : Nat} : (p.at i).1 = p.id := rfl

@[simp] theorem Ref.at_eq_at {p : Ref α} {i j : Nat} : p.at i = p.at j ↔ i = j := by
  simp [Ref.at]

-- A visible element lies in the slice's whole region.
@[simp] theorem Slice.region_at {s : Slice α} {i : Nat} :
    Slice.region s 0 (s.size : Int) (s.at i) ↔ i < s.size := by
  constructor
  · intro h; simp [Slice.region, Slice.at] at h; omega
  · intro hi
    have hNil : s.nil = false := by
      cases hn : s.nil
      · rfl
      · have := s.fits.2.2 hn; have := s.fits.1; omega
    exact ⟨hNil, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩

-- Two positions of one slice are the same location only when they agree.
@[simp] theorem Slice.at_eq_at {s : Slice α} {i j : Nat} : s.at i = s.at j ↔ i = j := by
  simp [Slice.at]

@[simp] theorem World.write_own (w : World) (l : Loc) (v : Val) : (w.write l v).own = w.own := rfl
@[simp] theorem World.write_next (w : World) (l : Loc) (v : Val) : (w.write l v).next = w.next := rfl
@[simp] theorem World.write_heap (w : World) (l x : Loc) (v : Val) :
    (w.write l v).heap x = if x = l then v else w.heap x := rfl
@[simp] theorem World.write_full (w : World) (l x : Loc) (v : Val) :
    (w.write l v).full x ↔ w.full x := Iff.rfl

-- A borrow of a view lends every position of it inside the capacity.
theorem Slice.view_share {s : Slice α} {lo hi : Int} {P : Loc → Prop}
    (h : ∀ l, Slice.region s lo hi l → P l) :
    ∀ i : Nat, lo.toNat ≤ i → i < hi.toNat → i < s.capacity → P (s.at i) := by
  intro i hLo hHi hCap
  have hNil : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; omega
  exact h _ ⟨hNil, rfl, by simp [Slice.at]; omega, by simp [Slice.at]; omega⟩

-- Borrowing through len(s)+1 grants the spare slot if the header has room.
theorem Slice.spare {s : Slice α} {P : Loc → Prop}
    (view : ∀ i : Nat, (s.size : Int).toNat ≤ i →
      i < (GV.word s.size + 1#64).toInt.toNat → i < s.capacity → P (s.at i))
    (room : s.size < s.capacity) : P (s.at s.size) := by
  have limit := s.fits.2.1
  have small : (GV.word s.size).toInt < 9223372036854775807 := by
    rw [size_signed]; omega
  have inc : (GV.word s.size + 1#64).toInt = (s.size : Int) + 1 :=
    (GV.signed_inc small).trans (by rw [size_signed])
  exact view _ (by omega) (by rw [inc]; omega) room

-- A position inside the capacity lies in a view's region when it is
-- between the bounds.
theorem Slice.region_view {s : Slice α} {lo hi : Int} {i : Nat} (hCap : i < s.capacity) :
    Slice.region s lo hi (s.at i) ↔ lo.toNat ≤ i ∧ i < hi.toNat := by
  have hNil : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; omega
  simp [Slice.region, Slice.at, hNil]

-- Forming a view checks its bounds against the capacity.
@[simp] theorem safe_subslice (s : Slice α) (lo hi : Int) :
    safe (subslice s lo hi) ↔ 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity := by
  unfold subslice; split <;> simp_all [GV.safe]

-- `make` checks its sizes; the fresh descriptor starts at slot 0.
@[simp] theorem safe_freshSlice {id limit : Nat} {n c : Int} :
    safe (freshSlice α id limit n c) ↔ 0 ≤ n ∧ n ≤ c ∧ c.toNat ≤ limit ∧ c.toNat < wordLimit := by
  unfold freshSlice; split <;> simp_all [GV.safe]

section
variable {id limit : Nat} {n c : Int} (h0 : 0 ≤ n) (h1 : n ≤ c) (h2 : c.toNat ≤ limit)
  (h3 : c.toNat < wordLimit)
include h0 h1 h2 h3

private theorem fresh_eq : freshSlice α id limit n c =
    .pure ⟨id, 0, n.toNat, c.toNat, false, by refine ⟨?_, h3, fun h => nomatch h⟩; omega, nofun⟩ := by
  unfold freshSlice; rw [dif_pos ⟨h0, h1, h2, h3⟩]

theorem freshSlice_id : (eval (freshSlice α id limit n c)).id = id := by
  rw [fresh_eq h0 h1 h2 h3]; rfl
theorem freshSlice_offset : (eval (freshSlice α id limit n c)).offset = 0 := by
  rw [fresh_eq h0 h1 h2 h3]; rfl
theorem freshSlice_size : (eval (freshSlice α id limit n c)).size = n.toNat := by
  rw [fresh_eq h0 h1 h2 h3]; rfl
theorem freshSlice_capacity : (eval (freshSlice α id limit n c)).capacity = c.toNat := by
  rw [fresh_eq h0 h1 h2 h3]; rfl
theorem freshSlice_nil : (eval (freshSlice α id limit n c)).nil = false := by
  rw [fresh_eq h0 h1 h2 h3]; rfl
theorem freshSlice_at (i : Nat) : (eval (freshSlice α id limit n c)).at i = (id, i) := by
  rw [fresh_eq h0 h1 h2 h3]; simp [Slice.at, GV.eval]
theorem freshSlice_region (a b : Int) : (eval (freshSlice α id limit n c)).region a b =
    fun l => l.1 = id ∧ a.toNat ≤ l.2 ∧ l.2 < b.toNat := by
  rw [fresh_eq h0 h1 h2 h3]; funext l; simp [Slice.region, GV.eval]
end

-- The nil slice: no elements and no capacity.
@[simp] theorem Slice.default_size : (default : Slice α).size = 0 := rfl
@[simp] theorem Slice.default_capacity : (default : Slice α).capacity = 0 := rfl
@[simp] theorem Slice.default_nil : (default : Slice α).nil = true := rfl
@[simp] theorem Slice.default_offset : (default : Slice α).offset = 0 := rfl
@[simp] theorem Ref.default_nil : (default : Ref α).nil = true := rfl
@[simp] theorem Dict.default_nil : (default : Dict κ α).nil = true := rfl

-- A new object. Its slots hold the listed values.
@[simp] theorem Ref.new_nil (id : Nat) : (Ref.new α id).nil = false := rfl
@[simp] theorem Ref.new_id (id : Nat) : (Ref.new α id).id = id := rfl
@[simp] theorem Ref.new_at (id i : Nat) : (Ref.new α id).at i = (id, i) := rfl
@[simp] theorem Dict.new_nil (id : Nat) : (Dict.new κ α id).nil = false := rfl
@[simp] theorem Dict.new_id (id : Nat) : (Dict.new κ α id).id = id := rfl
@[simp] theorem Dict.new_at (id : Nat) : (Dict.new κ α id).at = (id, 0) := rfl
@[simp] theorem noEntries_apply (w : World) (i : Nat) : noEntries w i = ([.entries []] : List Val).getD i .none := rfl
theorem Dict.entries_new [Mem κ] [Mem α] {w : World} :
    (Dict.new κ α w.next).entries (w.alloc (noEntries w)) = [] := by
  simp [Dict.entries, Dict.new, Dict.at, World.alloc, noEntries, cells]
theorem Dict.entries_store_new [Mem κ] [Mem α] [BEq κ] {w : World} {id : Nat} {key : κ} {x : α} :
    (Dict.new κ α id).entries (w.write (id, 0) ((Dict.new κ α id).update w key x)) =
      (key, x) :: ((Dict.new κ α id).entries w).filter (fun p => !(p.1 == key)) :=
  Dict.entries_update (m := Dict.new κ α id) rfl
@[simp] theorem cells_apply (vs : List Val) (w : World) (i : Nat) : cells vs w i = vs.getD i .none := rfl

-- Locations of two pointers, or of a pointer and a new object. Two pointers
-- may name the same object, so an equation of identities stays.
theorem Ref.at_eq_iff {p : Ref α} {q : Ref β} {i j : Nat} :
    (p.at i = q.at j) = (p.id = q.id ∧ i = j) := by
  simp only [Ref.at, Prod.mk.injEq]
-- Different pointers to objects name different objects.
theorem Ref.id_ne {p q : Ref α} (h : ¬ p = q) (hp : p.nil = false) (hq : q.nil = false) :
    p.id ≠ q.id := by
  obtain ⟨i, a, _⟩ := p
  obtain ⟨j, b, _⟩ := q
  rintro rfl
  exact h (by cases hp; cases hq; rfl)
theorem Ref.ne_of_id {p q : Ref α} (h : p.id ≠ q.id) : ¬ p = q := fun e => h (e ▸ rfl)
theorem Ref.ne_of_nil {p q : Ref α} (h : p.nil = true ∧ q.nil = false ∨ p.nil = false ∧ q.nil = true) :
    ¬ p = q := by
  rintro rfl
  rcases h with h | h <;> simp [h.1] at h
theorem Ref.eq_nil {p q : Ref α} (hp : p.nil = true) (hq : q.nil = true) : p = q := by
  obtain ⟨i, a, hi⟩ := p
  obtain ⟨j, b, hj⟩ := q
  cases hp; cases hq; cases hi rfl; cases hj rfl; rfl
theorem Ref.pair_eq_at {p : Ref α} {a b i : Nat} : ((a, b) = p.at i) = (a = p.id ∧ b = i) := by
  simp only [Ref.at, Prod.mk.injEq]
theorem Ref.at_eq_pair {p : Ref α} {a b i : Nat} : (p.at i = (a, b)) = (p.id = a ∧ i = b) := by
  simp only [Ref.at, Prod.mk.injEq]

@[simp] theorem Slice.extend_id (s : Slice α) (h) : (s.extend h).id = s.id := rfl
@[simp] theorem Slice.extend_offset (s : Slice α) (h) : (s.extend h).offset = s.offset := rfl
@[simp] theorem Slice.extend_size (s : Slice α) (h) : (s.extend h).size = s.size + 1 := rfl
@[simp] theorem Slice.extend_capacity (s : Slice α) (h) : (s.extend h).capacity = s.capacity := rfl
@[simp] theorem Slice.extend_nil (s : Slice α) (h) : (s.extend h).nil = false := rfl
@[simp] theorem Slice.extend_at (s : Slice α) (h) (i : Nat) : (s.extend h).at i = s.at i := rfl
theorem Slice.extend_region (s : Slice α) (h : s.size < s.capacity) (a b : Int) :
    (s.extend h).region a b = s.region a b := by
  funext l
  have : s.nil = false := by
    cases hn : s.nil
    · rfl
    · have := s.fits.2.2 hn; omega
  simp [Slice.region, this]

@[simp] theorem safe_appendCheck {w : World} {limit : Nat} {s : Slice α} :
    safe (appendCheck w limit s) ↔ (∀ i, i < s.size → 0 < w.own (s.at i)) ∧
      (s.size < s.capacity → w.full (s.at s.size)) ∧ (s.capacity ≤ s.size → s.size + 1 ≤ limit) ∧
      s.size + 1 < wordLimit := by
  simp [appendCheck, GV.safe]

theorem grown_bounds (w : World) (layout : Nat) (s : Slice α) :
    min (wordLimit - 1) (s.size + 1) ≤ grown w layout s ∧ grown w layout s < wordLimit := by
  unfold grown; omega

@[simp] theorem copied_apply [Mem α] (s : Slice α) (x zero : α) (w : World) (i : Nat) :
    copied s x zero w i =
      if i < s.size then w.heap (s.at i) else if i = s.size then Mem.enc x else Mem.enc zero := rfl

-- A length whose word is not zero is positive, whatever its size.
theorem word_ne_zero_pos {n : Nat} (h : ¬ GV.word n = 0#64) : 0 < n := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => exact Nat.succ_pos n

@[simp] theorem word_succ (n : Nat) : GV.word (n + 1) = GV.word n + 1#64 := by
  apply BitVec.eq_of_toNat_eq; simp [GV.word, Nat.add_mod]

theorem word_pred {n : Nat} (h : 0 < n) : GV.word (n - 1) = GV.word n - 1#64 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, word_succ, BitVec.add_sub_cancel]

@[simp] theorem natCast_add_one_toNat (n : Nat) : ((n : Int) + 1).toNat = n + 1 := by omega
@[simp] theorem natCast_succ_pred_toNat (n : Nat) : (((n + 1 : Nat) : Int) - 1).toNat = n := by omega

-- A nonnegative word is the word of its value.
theorem word_toInt_toNat {x : GV.Word} (h : 0 ≤ x.toInt) : GV.word x.toInt.toNat = x := by
  have hlt : x.toInt < 2 ^ 63 := by
    have := BitVec.toInt_lt (x := x); simpa using this
  apply BitVec.eq_of_toInt_eq
  rw [GV.signed_word (by show _ < 9223372036854775808; omega)]
  omega

-- A fresh object: the allocator holds each slot in full.
@[simp] theorem World.alloc_next (w : World) (init : Nat → Val) : (w.alloc init).next = w.next + 1 := rfl
@[simp] theorem World.alloc_own (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).own l = if l.1 = w.next then 1 else w.own l := rfl
@[simp] theorem World.alloc_heap (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).heap l = if l.1 = w.next then init l.2 else w.heap l := rfl
@[simp] theorem World.alloc_full (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).full l ↔ if l.1 = w.next then True else w.full l := by
  unfold World.full; split <;> simp_all
@[simp] theorem zeros_apply [Mem α] (z : α) (w : World) (i : Nat) : zeros α z w i = Mem.enc z := rfl
@[simp] theorem listed_apply [Mem α] (z : α) (items : List α) (w : World) (i : Nat) :
    listed z items w i = Mem.enc (items.getD i z) := rfl
@[simp] theorem Slice.at_fst {s : Slice α} {i : Nat} : (s.at i).1 = s.id := rfl

@[simp] theorem safe_checkRegion (s : Slice α) (lo hi : Int) :
    safe (checkRegion s lo hi) ↔ 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ s.capacity := by
  simp [checkRegion, GV.safe]

-- A view in bounds shares the backing object from its low bound on.
section
variable {s : Slice α} {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi.toNat ≤ s.capacity)
include h0 h1 h2

theorem subslice_at (i : Nat) : (eval (subslice s lo hi)).at i = s.at (lo.toNat + i) := by
  simp [subslice, h0, h1, h2, GV.eval, Slice.at, Nat.add_assoc]

theorem subslice_size : (eval (subslice s lo hi)).size = hi.toNat - lo.toNat := by
  simp [subslice, h0, h1, h2, GV.eval]

theorem subslice_capacity : (eval (subslice s lo hi)).capacity = s.capacity - lo.toNat := by
  simp [subslice, h0, h1, h2, GV.eval]

theorem subslice_id : (eval (subslice s lo hi)).id = s.id := by
  simp [subslice, h0, h1, h2, GV.eval]

theorem subslice_nil : (eval (subslice s lo hi)).nil = s.nil := by
  simp [subslice, h0, h1, h2, GV.eval]

theorem subslice_region (a b : Int) : (eval (subslice s lo hi)).region a b =
    s.region (lo.toNat + a.toNat : Nat) (lo.toNat + b.toNat : Nat) := by
  funext l
  simp only [subslice, h0, h1, h2, and_self, dif_pos, GV.eval, Slice.region, Nat.add_assoc, Int.toNat_natCast]

-- A slice of a slice is a slice of the first one, and so is a fresh one of a
-- smaller length. Nested views don't pile up.
theorem subslice_subslice {a b : Int} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b.toNat ≤ s.capacity - lo.toNat) :
    eval (subslice (eval (subslice s lo hi)) a b) = eval (subslice s (lo + a) (lo + b)) := by
  have h : subslice s lo hi = .pure (eval (subslice s lo hi)) := by
    unfold subslice; rw [dif_pos ⟨h0, h1, h2⟩]; rfl
  have hc' : b.toNat ≤ (eval (subslice s lo hi)).capacity := by rwa [subslice_capacity h0 h1 h2]
  have offset : (eval (subslice s lo hi)).offset = s.offset + lo.toNat := by
    unfold subslice; rw [dif_pos ⟨h0, h1, h2⟩]; rfl
  have id := subslice_id h0 h1 h2
  have capacity := subslice_capacity h0 h1 h2
  have empty := subslice_nil h0 h1 h2
  generalize eval (subslice s lo hi) = t at *
  unfold subslice
  rw [dif_pos ⟨ha, hb, hc'⟩, dif_pos ⟨by omega, by omega, by omega⟩]
  simp only [GV.eval, Slice.mk.injEq, id, capacity, empty, offset, true_and, and_true]
  omega

theorem getD_view [Mem α] {w : World} {i : Nat} {x : α} (h : i < hi.toNat - lo.toNat) :
    ((eval (subslice s lo hi)).contents w).getD i x = Mem.dec (w.heap (s.at (lo.toNat + i))) := by
  rw [Slice.getD_contents (by rwa [subslice_size h0 h1 h2]), subslice_at h0 h1 h2]
end

theorem subslice_fresh {id limit : Nat} {n c b : Int} (h0 : 0 ≤ n) (h1 : n ≤ c) (h2 : c.toNat ≤ limit)
    (h3 : c.toNat < wordLimit) (hb : 0 ≤ b) (hc : b ≤ c) :
    eval (subslice (eval (freshSlice α id limit n c)) 0 b) = eval (freshSlice α id limit b c) := by
  rw [fresh_eq h0 h1 h2 h3, fresh_eq hb hc h2 h3]
  simp only [subslice, GV.eval]
  rw [dif_pos ⟨by omega, hb, by omega⟩]
  simp only [GV.eval, Int.toNat_zero, Nat.sub_zero, Nat.add_zero]

-- A location in a slice's region is one of its positions.
theorem Slice.region_elim {s : Slice α} {lo hi : Int} {l : Loc} (h : Slice.region s lo hi l) :
    ∃ k, l = s.at k ∧ lo.toNat ≤ k ∧ k < hi.toNat := by
  obtain ⟨_, h1, h2, h3⟩ := h
  refine ⟨l.2 - s.offset, ?_, by omega, by omega⟩
  obtain ⟨a, b⟩ := l
  simp only at h1 h2 h3
  simp [Slice.at, h1]; omega

theorem Frame.next_le {region moved : Loc → Prop} {start w : World} (h : Frame region moved start w) :
    start.next ≤ w.next := h.1

-- A frame keeps the shares of objects that existed at its start, unless a
-- call took or returned them.
theorem Frame.keeps_own {region moved : Loc → Prop} {start w : World} {l : Loc}
    (h : Frame region moved start w) (hv : start.valid) (still : ¬ moved l) (hs : 0 < start.own l) :
    0 < w.own l := by
  rw [(h.2.2 l (World.held hv hs)).1 still]; exact hs

theorem Frame.keeps_full {region moved : Loc → Prop} {start w : World} {l : Loc}
    (h : Frame region moved start w) (hv : start.valid) (still : ¬ moved l) (hs : start.full l) :
    w.full l := by
  unfold World.full at *
  rw [(h.2.2 l (World.held hv (World.full_pos hs))).1 still]; exact hs

theorem Frame.keeps_part {region moved : Loc → Prop} {start w : World} {l : Loc} {q : Rat}
    (h : Frame region moved start w) (hv : start.valid) (still : ¬ moved l) (pos : 0 < start.own l)
    (hs : q ≤ start.own l) : q ≤ w.own l := by
  rw [(h.2.2 l (World.held hv pos)).1 still]; exact hs

-- Shares that no call took or returned are the same.
theorem Frame.still {region moved : Loc → Prop} {start w : World} (h : Frame region moved start w)
    (none : ∀ l, ¬ moved l) : Frame region (fun _ => False) start w :=
  ⟨h.1, h.2.1, fun l hl => ⟨fun _ => (h.2.2 l hl).1 (none l), (h.2.2 l hl).2⟩⟩

-- A nonempty slice with a read share belongs to an existing object.
theorem Slice.exists_of_share {s : Slice α} {w : World} (hValid : w.valid)
    (h : ∀ i, i < s.size → 0 < w.own (s.at i)) (hPos : 0 < s.size) : s.id < w.next :=
  World.held hValid (h 0 hPos)

-- A position of an existing slice is not in a later allocation.
theorem Slice.at_ne_new {s : Slice α} {n : Nat} (h : s.id < n) (k i : Nat) :
    ((n, k) = s.at i) ↔ False := by
  simp only [Slice.at, Prod.mk.injEq, iff_false, not_and]
  intro h'
  omega

-- A slice whose backing is held and new since `w` is owned.
theorem Slice.owned_of {w w' : World} {s : Slice α}
    (full : ∀ l, s.region 0 s.capacity l → w'.full l)
    (new : ∀ l, s.region 0 s.capacity l → w.next ≤ l.1) : s.owned w w' := by
  by_cases h : 0 < s.capacity
  · have nn : s.nil = false := by
      cases hn : s.nil
      · rfl
      · have := s.fits.2.2 hn; omega
    have at_ : ∀ i, i < s.capacity → s.region 0 s.capacity (s.at i) := fun i hi =>
      ⟨nn, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩
    exact Or.inr ⟨new _ (at_ 0 h), fun i hi => full _ (at_ i hi)⟩
  · exact Or.inl (by omega)

theorem Ref.owned_of {w w' : World} {p : Ref α} (full : ∀ l, p.region l → w'.full l)
    (new : ∀ l, p.region l → w.next ≤ l.1) : p.owned w w' := by
  cases hn : p.nil
  · exact Or.inr ⟨new (p.at 0) ⟨hn, rfl⟩, fun i => full _ ⟨hn, rfl⟩⟩
  · exact Or.inl hn

-- An owned slice stays owned across a later call.
theorem Slice.owned_frame {w₀ w₁ w₂ : World} {s : Slice α} {region moved : Loc → Prop}
    (hs : s.owned w₀ w₁) (hf : Frame region moved w₁ w₂) (hv : w₁.valid)
    (still : ∀ i, i < s.capacity → ¬ moved (s.at i)) : s.owned w₀ w₂ := by
  rcases hs with hNil | ⟨hle, hfull⟩
  · exact Or.inl hNil
  · exact Or.inr ⟨hle, fun i hi => Frame.keeps_full hf hv (still i hi) (hfull i hi)⟩

-- An owned pointer that is not nil grants every slot of a new object.
theorem Ref.owned_full {w w' : World} {p : Ref α} {i : Nat} (h : p.owned w w')
    (hn : p.nil = false) : w'.full (p.at i) := by
  rcases h with hNil | ⟨_, hf⟩
  · rw [hNil] at hn; exact Bool.noConfusion hn
  · exact hf i

theorem Ref.owned_own {w w' : World} {p : Ref α} {i : Nat} (h : p.owned w w')
    (hn : p.nil = false) : 0 < w'.own (p.at i) :=
  World.full_pos (Ref.owned_full h hn)

theorem Ref.owned_next {w w' : World} {p : Ref α} (h : p.owned w w') (hn : p.nil = false) :
    w.next ≤ p.id := by
  rcases h with hNil | ⟨hle, _⟩
  · rw [hNil] at hn; exact Bool.noConfusion hn
  · exact hle

-- A pointer with a share existed before the next object of its world.
theorem Ref.id_held {w : World} {p : Ref α} {k : Nat} (hv : w.valid)
    (pos : 0 < w.own (p.at k)) : p.id < w.next :=
  World.held hv pos

-- An owned pointer stays owned across a later call.
theorem Ref.owned_frame {w₀ w₁ w₂ : World} {p : Ref α} {region moved : Loc → Prop}
    (hs : p.owned w₀ w₁) (hf : Frame region moved w₁ w₂) (hv : w₁.valid)
    (still : ∀ i, ¬ moved (p.at i)) : p.owned w₀ w₂ := by
  rcases hs with hNil | ⟨hle, hfull⟩
  · exact Or.inl hNil
  · exact Or.inr ⟨hle, fun i => Frame.keeps_full hf hv (still i) (hfull i)⟩

theorem Ref.at_region {p : Ref α} (hn : p.nil = false) (i : Nat) : p.region (p.at i) :=
  ⟨hn, rfl⟩


/-! ### Steps of the closing tactics -/

-- A slice with capacity is not nil.
theorem Slice.nil_false {s : Slice α} (h : 0 < s.capacity) : s.nil = false := by
  cases hn : s.nil
  · rfl
  · have := s.fits.2.2 hn; omega

-- A position of a slice lies in its region between the bounds.
theorem Slice.region_at_iff {s : Slice α} {lo hi : Int} {i : Nat} :
    Slice.region s lo hi (s.at i) ↔ s.nil = false ∧ lo.toNat ≤ i ∧ i < hi.toNat := by
  simp only [Slice.region, Slice.at, true_and, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]

-- A location in a slice's region is one of its positions.
theorem Slice.region_exists {s : Slice α} {lo hi : Int} {l : Loc} (h : Slice.region s lo hi l) :
    ∃ i, l = s.at i ∧ s.nil = false ∧ lo.toNat ≤ i ∧ i < hi.toNat := by
  obtain ⟨a, b⟩ := l
  obtain ⟨hn, hid, hlo, hhi⟩ := h
  refine ⟨b - s.offset, ?_, hn, by simp only at hlo; omega, by simp only at hhi; omega⟩
  simp only at hid hlo
  simp only [Slice.at, hid, Prod.mk.injEq, true_and]
  omega

-- An owned slice: the caller holds each position inside its capacity in
-- full, and a slice with capacity is new.
theorem Slice.owned_full {w w' : World} {s : Slice α} {i : Nat} (h : s.owned w w')
    (hi : i < s.capacity) : w'.full (s.at i) := by
  rcases h with hn | ⟨_, hf⟩
  · omega
  · exact hf i hi

theorem Slice.owned_own {w w' : World} {s : Slice α} {i : Nat} (h : s.owned w w')
    (hi : i < s.capacity) : 0 < w'.own (s.at i) :=
  World.full_pos (Slice.owned_full h hi)

theorem Slice.owned_next {w w' : World} {s : Slice α} (h : s.owned w w')
    (hc : 0 < s.capacity) : w.next ≤ s.id := by
  rcases h with hn | ⟨hle, _⟩
  · omega
  · exact hle

-- A slice with a share in a valid world existed before its next object.
theorem Slice.id_held {w : World} {s : Slice α} {k : Nat} (hv : w.valid)
    (pos : 0 < w.own (s.at k)) : s.id < w.next :=
  World.held hv pos

-- A frame keeps the value of a location that had a share at its start and
-- lies outside its region.
theorem Frame.heap_held {r m : Loc → Prop} {start w : World} (h : Frame r m start w) {l : Loc}
    (hv : start.valid) (pos : 0 < start.own l) (out : ¬ r l) : w.heap l = start.heap l :=
  (h.2.2 l (World.held hv pos)).2 out

-- A call keeps the locations of older objects outside its region.
theorem Frame.heap_outside {r m : Loc → Prop} {start w : World} (h : Frame r m start w) {l : Loc}
    (old : l.1 < start.next) (out : ¬ r l) : w.heap l = start.heap l :=
  (h.2.2 l old).2 out

theorem Frame.own_outside {r m : Loc → Prop} {start w : World} (h : Frame r m start w) {l : Loc}
    (old : l.1 < start.next) (still : ¬ m l) : w.own l = start.own l :=
  (h.2.2 l old).1 still

-- A call or loop keeps the contents of a slice outside its region.
theorem Frame.contents_held [Mem α] {r m : Loc → Prop} {start w : World} (h : Frame r m start w)
    {s : Slice α} (hv : start.valid) (pos : ∀ i, i < s.size → 0 < start.own (s.at i))
    (out : ∀ i, i < s.size → ¬ r (s.at i)) : s.contents w = s.contents start := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have inside : i < s.size := by simpa using hi
  simp [h.heap_held hv (pos i inside) (out i inside)]

-- The same for the decoded value, in either direction.
theorem Frame.dec_held {r m : Loc → Prop} {start w : World} (h : Frame r m start w)
    {β : Type} [Mem β] {l : Loc} (hv : start.valid)
    (pos : 0 < start.own l) (out : ¬ r l) :
    (Mem.dec (w.heap l) : β) = Mem.dec (start.heap l) := by
  rw [Frame.heap_held h hv pos out]

theorem Frame.dec_held_symm {r m : Loc → Prop} {start w : World} (h : Frame r m start w)
    {β : Type} [Mem β] {l : Loc} (hv : start.valid)
    (pos : 0 < start.own l) (out : ¬ r l) :
    (Mem.dec (start.heap l) : β) = Mem.dec (w.heap l) :=
  (Frame.dec_held h hv pos out).symm

-- An allocation keeps the shares and values of existing objects.
theorem World.alloc_keeps_own {w : World} {init : Nat → Val} {l : Loc} (hv : w.valid)
    (h : 0 < w.own l) : 0 < (w.alloc init).own l := by
  rw [World.alloc_own, if_neg (Nat.ne_of_lt (World.held hv h))]; exact h

theorem World.alloc_keeps_full {w : World} {init : Nat → Val} {l : Loc} (hv : w.valid)
    (h : w.full l) : (w.alloc init).full l := by
  rw [World.alloc_full, if_neg (Nat.ne_of_lt (World.held hv (World.full_pos h)))]; exact h

theorem World.alloc_keeps_heap {w : World} {init : Nat → Val} {l : Loc} (hv : w.valid)
    (h : 0 < w.own l) : (w.alloc init).heap l = w.heap l := by
  rw [World.alloc_heap, if_neg (Nat.ne_of_lt (World.held hv h))]

-- The new object of an allocation is held in full.
theorem World.alloc_new_full {w : World} {init : Nat → Val} {l : Loc} (h : l.1 = w.next) :
    (w.alloc init).full l := by
  rw [World.alloc_full, if_pos h]; trivial

theorem World.alloc_new_own {w : World} {init : Nat → Val} {l : Loc} (h : l.1 = w.next) :
    0 < (w.alloc init).own l :=
  World.full_pos (World.alloc_new_full h)

-- A write keeps every share.
theorem World.write_keeps_own {w : World} {l x : Loc} {v : Val} (h : 0 < w.own x) :
    0 < (w.write l v).own x := h

theorem World.write_keeps_full {w : World} {l x : Loc} {v : Val} (h : w.full x) :
    (w.write l v).full x := h

-- A location compared with a slice position, component by component.
theorem Slice.pair_eq_at {s : Slice α} {a b i : Nat} :
    ((a, b) = s.at i) = (a = s.id ∧ b = s.offset + i) := by
  simp only [Slice.at, Prod.mk.injEq]

theorem Slice.at_eq_pair {s : Slice α} {a b i : Nat} :
    (s.at i = (a, b)) = (s.id = a ∧ s.offset + i = b) := by
  simp only [Slice.at, Prod.mk.injEq]

-- An owned buffer with capacity exists in the world it is owned in.
theorem Slice.owned_held {w w' : World} {s : Slice α} (h : s.owned w w') (hv : w'.valid)
    (hc : 0 < s.capacity) : s.id < w'.next :=
  World.held hv (World.full_pos (Slice.owned_full h hc))

-- An owned buffer is disjoint from a location that had a share before it.
theorem Slice.region_owned_ne {w w' : World} {s : Slice α} {lo hi : Int} {l : Loc}
    (h : s.owned w w') (hv : w.valid) (pos : 0 < w.own l) (top : hi.toNat ≤ s.capacity) :
    ¬ s.region lo hi l := by
  have hx : l.1 < w.next := World.held hv pos
  intro hr
  rcases h with hn | ⟨hle, _⟩
  · have := hr.2.2; omega
  · have : l.1 = s.id := hr.2.1
    omega

/-! ### Permissions

What a function has to hold at a loop and at its end. -/

theorem Access.any_both {a b : Access} {l : Loc} : (a.both b).any l ↔ a.any l ∨ b.any l := by
  simp only [Access.any, Access.both]; grind

theorem Access.lost_self {a : Access} {l : Loc} : Access.Lost a a l ↔ False := by
  simp only [Access.Lost]; grind

theorem Access.held_none {q : Shares} {w : World} : Access.none.Held q w :=
  ⟨trivial, fun _ h => h.elim, fun _ h => h.elim⟩

theorem Access.Held.both {a b : Access} {q : Shares} {w : World} (ha : a.Held q w) (hb : b.Held q w)
    (h : a.Apart b) : (a.both b).Held q w :=
  ⟨⟨ha.1, hb.1, h⟩, fun l hl => hl.elim (ha.2.1 l) (hb.2.1 l),
    fun l hl => hl.elim (ha.2.2 l) (hb.2.2 l)⟩

-- A function still has its borrows if they name the same locations as on
-- entry and no call took a share of them. What it needs beyond them is
-- shown separately.
theorem Scope.has {c : Contract A B} {q : Shares} {w₀ w : World} {a : A} {d : Loc → Prop}
    {g : Access} (start : Start c q w₀ a) (same : c.keeps w.seen a = c.keeps w₀.seen a)
    (still : ∀ l, (c.keeps w₀.seen a).any l → ¬ d l)
    (more : (∀ l, (c.keeps w₀.seen a).any l → l.1 < w₀.next) →
      g.Held q w ∧ (c.keeps w₀.seen a).Apart g) : (c.scope q w₀ a).Has d w g := by
  intro hF hV
  show ((c.keeps w.seen a).both g).Held q w
  rw [same]
  have writes : ∀ l, (c.keeps w₀.seen a).writes l → w₀.full l := fun l h => start.writes l (.inl h)
  have reads : ∀ l, (c.keeps w₀.seen a).reads l → 0 < w₀.own l := fun l h => by
    have := start.reads l (.inl h); have := (start.part l).1; grind
  have old : ∀ l, (c.keeps w₀.seen a).any l → l.1 < w₀.next := fun l h =>
    World.held start.valid (h.elim (reads l) fun h => World.full_pos (writes l h))
  have more := more old
  exact Access.Held.both ⟨start.apart.1, fun l h => Frame.keeps_full hF start.valid (still l (.inr h)) (writes l h),
    fun l h => Frame.keeps_part hF start.valid (still l (.inl h)) (reads l h) (start.reads l (.inl h))⟩
    more.1 more.2

theorem Scope.has_none {c : Contract A B} {q : Shares} {w₀ w : World} {a : A} {d : Loc → Prop}
    (start : Start c q w₀ a) (same : c.keeps w.seen a = c.keeps w₀.seen a)
    (still : ∀ l, (c.keeps w₀.seen a).any l → ¬ d l) : (c.scope q w₀ a).Has d w .none :=
  Scope.has start same still fun _ => ⟨Access.held_none, fun _ => ⟨fun _ h => h.elim id id, fun h => h.elim⟩⟩

theorem Start.pos {c : Contract A B} {q : Shares} {w : World} {a : A} (start : Start c q w a) {l : Loc}
    (h : (c.needs w a).reads l) : 0 < w.own l := by
  have := start.reads l h; have := (start.part l).1; grind

-- A full share is as much as any function lends or asks for.
theorem World.full_part {w : World} {q : Shares} {l : Loc} (hq : Part q) (h : w.full l) : q l ≤ w.own l := by
  have := (hq l).2; unfold World.full at h; grind

-- What a call gives in full is new, unless the call was lent it and returns
-- something else for it.
theorem Gains.new {c : Contract A B} {q : Shares} {w w' : World} {a : A} {r : B}
    (h : Gains q (c.needs w a) (c.returns w a r w') w w') (apart : (c.returns w a r w').apart)
    (still : ∀ l, ¬ c.moved w a w' l) {l : Loc} (hl : (c.gives w.seen a r w'.seen).writes l) :
    w.next ≤ l.1 := by
  have h1 := h.source l (.inr (.inr hl))
  have h2 := still l
  have h3 := (apart.2.2 l).2 hl
  simp only [Contract.needs, Access.any, Access.both, Contract.moved, Access.Lost] at h1 h2 h3
  grind

-- The simple commands.
theorem vc_dite {o : Calls} {x : Scope} {σ R : Type} {p : Prop} [Decidable p] {A : p → Cmd σ R}
    {B : ¬ p → Cmd σ R} {d : Loc → Prop} {w : World} {s : σ} {q : Post σ R} :
    vc o x (dite p A B) d w s q ↔ (∀ h : p, vc o x (A h) d w s q) ∧ (∀ h : ¬ p, vc o x (B h) d w s q) := by
  by_cases hp : p <;> simp [hp]

end GV.Mem

/-! ## Steps of the walker

`go_mem_vcs` applies one of these lemmas to each command. They restate `vc`
with a name for each value and world. -/

namespace GV.Mem

variable {o : Calls} {x : Scope} {σ R : Type} {d : Loc → Prop} {w : World} {s : σ} {q : Post σ R}

theorem vc_skip (next : q .next d w s) : vc o x .skip d w s q := next

theorem vc_assign {e : World → σ → Expr σ} (safe : GV.safe (e w s)) (next : q .next d w (eval (e w s))) :
    vc o x (.assign e) d w s q := ⟨safe, next⟩

theorem vc_set {e : World → σ → Expr τ} {f : σ → τ → σ} (safe : GV.safe (e w s))
    (next : ∀ v, eval (e w s) = v → q .next d w (f s v)) : vc o x (.set e f) d w s q :=
  ⟨⟨safe, trivial⟩, next _ rfl⟩

theorem vc_seq {a b : Cmd σ R} (first : vc o x a d w s fun r d w s => match r with
      | .next => vc o x b d w s q
      | r => q r d w s) : vc o x (.seq a b) d w s q := first

theorem vc_bind {e : World → σ → Expr τ} {k : τ → Cmd σ R} (safe : GV.safe (e w s))
    (next : ∀ v, eval (e w s) = v → GV.safe (e w s) → vc o x (k v) d w s q) : vc o x (.bind e k) d w s q :=
  ⟨safe, next _ rfl safe⟩

-- What a proof needs to know about a new slice.
theorem freshSlice_facts {α : Type} {id limit : Nat} {n c : Int} {v : Slice α}
    (h : eval (freshSlice α id limit n c) = v) (ok : safe (freshSlice α id limit n c)) :
    v.id = id ∧ v.offset = 0 ∧ v.size = n.toNat ∧ v.capacity = c.toNat ∧ v.nil = false := by
  subst h
  unfold freshSlice at ok ⊢
  split at ok
  · rename_i h; simp only [dif_pos h, GV.eval, and_self]
  · exact ok.elim

theorem vc_branch {e : World → σ → Expr Bool} {a b : Cmd σ R} (cond : GV.safe (e w s))
    (yes : eval (e w s) = true → vc o x a d w s q) (no : eval (e w s) = false → vc o x b d w s q) :
    vc o x (.branch e a b) d w s q := ⟨cond, yes, no⟩

-- Keep one name for a joined local. Expanding nested conditional values
-- by substitution would copy earlier expressions into both arms again.
structure Joined (test : Bool) (yes no value : τ) : Prop where
  eq : (if test then yes else no) = value

theorem Joined.of_true {test : Bool} {a b : τ} (h : test = true) : Joined test a b a :=
  ⟨by simp only [h, ↓reduceIte]⟩

theorem Joined.of_false {test : Bool} {a b : τ} (h : test = false) : Joined test a b b :=
  ⟨by simp only [h, Bool.false_eq_true, ↓reduceIte]⟩

theorem vc_join {e : World → σ → Expr Bool} {a b : World → σ → Expr τ} {f : σ → τ → σ}
    (cond : safe (e w s))
    (yes : eval (e w s) = true → safe (a w s))
    (no : eval (e w s) = false → safe (b w s))
    (next : ∀ v, Joined (eval (e w s)) (eval (a w s)) (eval (b w s)) v → q .next d w (f s v)) :
    vc o x (.branch e (.set a f) (.set b f)) d w s q := by
  apply vc_branch cond
  · intro h
    exact ⟨⟨yes h, trivial⟩, next _ (.of_true h)⟩
  · intro h
    exact ⟨⟨no h, trivial⟩, next _ (.of_false h)⟩

theorem vc_join_then {e : World → σ → Expr Bool} {a : World → σ → Expr τ} {f : σ → τ → σ}
    {old : τ} (kept : f s old = s) (cond : safe (e w s))
    (yes : eval (e w s) = true → safe (a w s))
    (next : ∀ v, Joined (eval (e w s)) (eval (a w s)) old v → q .next d w (f s v)) :
    vc o x (.branch e (.set a f) .skip) d w s q := by
  apply vc_branch cond
  · intro h
    exact ⟨⟨yes h, trivial⟩, next _ (.of_true h)⟩
  · intro h
    apply vc_skip
    rw [← kept] -- only change the state passed to q
    exact next _ (.of_false h)

theorem vc_join_else {e : World → σ → Expr Bool} {b : World → σ → Expr τ} {f : σ → τ → σ}
    {old : τ} (kept : f s old = s) (cond : safe (e w s))
    (no : eval (e w s) = false → safe (b w s))
    (next : ∀ v, Joined (eval (e w s)) old (eval (b w s)) v → q .next d w (f s v)) :
    vc o x (.branch e .skip (.set b f)) d w s q := by
  apply vc_branch cond
  · intro h
    apply vc_skip
    rw [← kept]
    exact next _ (.of_true h)
  · intro h
    exact ⟨⟨no h, trivial⟩, next _ (.of_false h)⟩

theorem vc_store {l : World → σ → Expr Loc} {v : World → σ → Expr Val} (loc : safe (l w s))
    (value : safe (v w s)) (share : w.full (eval (l w s)))
    (next : ∀ w', w.write (eval (l w s)) (eval (v w s)) = w' → q .next d w' s) :
    vc o x (.store l v) d w s q := ⟨loc, value, share, next _ rfl⟩

theorem vc_alloc {init : World → σ → Nat → Val} {k : Nat → Cmd σ R}
    (next : vc o x (k w.next) d (w.alloc (init w s)) s q) : vc o x (.alloc init k) d w s q := next

theorem vc_call {id : Nat} {c : Contract A B} {a : World → σ → Expr A} {k : B → Cmd σ R}
    (args : safe (a w s)) (meets : Meets o id c)
    (apart : (c.needs w (eval (a w s))).apart)
    (writes : ∀ l, (c.needs w (eval (a w s))).writes l → w.full l)
    (reads : ∀ l, (c.needs w (eval (a w s))).reads l → 0 < w.own l)
    (pre : ∀ lent, (c.needs w (eval (a w s))).Permits lent → claim (c.pre (w.hold lent) (eval (a w s))))
    (next : ∀ r w' lent back, claim (c.post (w.hold lent) (eval (a w s)) r (w'.hold back)) →
      (c.returns w (eval (a w s)) r w').apart →
      (∀ l, (c.gives w.seen (eval (a w s)) r w'.seen).writes l → w'.full l) →
      (∀ l, (c.gives w.seen (eval (a w s)) r w'.seen).reads l → 0 < w'.own l) →
      (∀ l, (c.gives w.seen (eval (a w s)) r w'.seen).reads l →
        ((c.needs w (eval (a w s))).reads l → x.part l ≤ w.own l) → x.part l ≤ w'.own l) →
      (∀ l, (c.gives w.seen (eval (a w s)) r w'.seen).any l →
        w.next ≤ l.1 ∨ (c.needs w (eval (a w s))).any l) →
      Frame (c.needs w (eval (a w s))).writes (c.moved w (eval (a w s)) w') w w' → w'.valid →
      vc o x (k r) (fun l => d l ∨ c.moved w (eval (a w s)) w' l) w' s q) :
    vc o x (.call id c a k) d w s q :=
  ⟨args, meets, ⟨apart, writes, reads⟩, pre, fun r w' lent back h ha g hF hV =>
    next r w' lent back h ha (fun l h => g.full l (.inr h)) (fun l h => g.pos l (.inr h))
      (fun l h => g.part l (.inr h)) (fun l h => g.source l (h.imp .inr .inr)) hF hV⟩

-- The same for a call whose borrows name a location by what memory holds. A
-- write of the call can change which location that is.
theorem vc_call_moving {id : Nat} {c : Contract A B} {a : World → σ → Expr A} {k : B → Cmd σ R}
    (args : safe (a w s)) (meets : Meets o id c)
    (apart : (c.needs w (eval (a w s))).apart)
    (writes : ∀ l, (c.needs w (eval (a w s))).writes l → w.full l)
    (reads : ∀ l, (c.needs w (eval (a w s))).reads l → 0 < w.own l)
    (pre : ∀ lent, (c.needs w (eval (a w s))).Permits lent → claim (c.pre (w.hold lent) (eval (a w s))))
    (next : ∀ r w' lent back, claim (c.post (w.hold lent) (eval (a w s)) r (w'.hold back)) →
      (c.returns w (eval (a w s)) r w').apart →
      (∀ l, (c.returns w (eval (a w s)) r w').writes l → w'.full l) →
      (∀ l, (c.returns w (eval (a w s)) r w').reads l → 0 < w'.own l) →
      (∀ l, (c.returns w (eval (a w s)) r w').reads l →
        ((c.needs w (eval (a w s))).reads l → x.part l ≤ w.own l) → x.part l ≤ w'.own l) →
      (∀ l, (c.returns w (eval (a w s)) r w').any l →
        w.next ≤ l.1 ∨ (c.needs w (eval (a w s))).any l) →
      Frame (c.needs w (eval (a w s))).writes (c.moved w (eval (a w s)) w') w w' → w'.valid →
      vc o x (k r) (fun l => d l ∨ c.moved w (eval (a w s)) w' l) w' s q) :
    vc o x (.call id c a k) d w s q :=
  ⟨args, meets, ⟨apart, writes, reads⟩, pre, fun r w' lent back h ha g hF hV =>
    next r w' lent back h ha g.full g.pos g.part g.source hF hV⟩

theorem vc_loop {t i : World → σ → Expr Bool} {h : World → σ → Access} {m : World → σ → Expr Int}
    {b p : Cmd σ R} (keep : World → σ → Prop) (kept : keep w s) (init : Inv (i w s) (m w s))
    (has : x.Has d w (h w s))
    (step : ∀ w' s', keep w' s' → Frame x.needs.writes (x.moved w') x.start w' → w'.valid →
      ((x.keeps w'.seen).both (h w' s')).apart →
      (∀ l, ((x.keeps w'.seen).both (h w' s')).writes l → w'.full l) →
      (∀ l, ((x.keeps w'.seen).both (h w' s')).reads l → x.part l ≤ w'.own l) →
      Inv (i w' s') (m w' s') →
      safe (t w' s') ∧
      (eval (t w' s') = true → vc o x b (x.moved w') w' s' fun r d w'' s'' => match r with
        | .brk => q .next d w'' s''
        | .ret r => q (.ret r) d w'' s''
        | _ => vc o x p d w'' s'' fun r d w'' s'' =>
            r = .next ∧ Next x i h m keep (eval (m w' s')) d w'' s'') ∧
      (eval (t w' s') = false → q .next (x.moved w') w' s')) :
    vc o x (.loop t i h m b p) d w s q :=
  ⟨keep, kept, init, has, fun w' s' hk hF hV hH hI => step w' s' hk hF hV hH.1 hH.2.1 hH.2.2 hI⟩

-- What an assert states is known from there on.
theorem vc_check {id : Nat} {e : World → σ → Expr Bool} (fact : claim (e w s))
    (next : claim (e w s) → q .next d w s) : vc o x (.check id e none) d w s q :=
  ⟨fact, nofun, next fact⟩

theorem vc_check_held {id : Nat} {e : World → σ → Expr Bool} {a : World → σ → Access}
    (apart : (a w s).apart) (writes : ∀ l, (a w s).writes l → w.full l)
    (reads : ∀ l, (a w s).reads l → 0 < w.own l) (fact : claim (e w s))
    (next : claim (e w s) → (a w s).apart → (∀ l, (a w s).writes l → w.full l) →
      (∀ l, (a w s).reads l → 0 < w.own l) → q .next d w s) : vc o x (.check id e (some a)) d w s q :=
  ⟨fact, fun _ h => Option.some.inj h ▸ ⟨apart, writes, reads⟩, next fact apart writes reads⟩

theorem vc_brk (next : q .brk d w s) : vc o x .brk d w s q := next
theorem vc_cont (next : q .cont d w s) : vc o x .cont d w s q := next
theorem vc_ret {e : World → σ → Expr R} (safe : GV.safe (e w s)) (next : q (.ret (eval (e w s))) d w s) :
    vc o x (.ret e) d w s q := ⟨safe, next⟩

-- What `Scope.Has` asks for, part by part.
theorem Scope.has_parts {a : Access}
    (apart : Frame x.needs.writes d x.start w → w.valid → ((x.keeps w.seen).both a).apart)
    (writes : Frame x.needs.writes d x.start w → w.valid → ∀ l, ((x.keeps w.seen).both a).writes l → w.full l)
    (reads : Frame x.needs.writes d x.start w → w.valid → ∀ l, ((x.keeps w.seen).both a).reads l → x.part l ≤ w.own l) :
    x.Has d w a := fun f v => ⟨apart f v, writes f v, reads f v⟩

/-! ### Permissions as facts about locations -/

-- No location belongs to both regions.
def Sep (r s : Loc → Prop) : Prop := ∀ l, r l → ¬ s l

theorem Access.apart_iff {a b : Access} : a.Apart b ↔
    Sep a.writes b.reads ∧ Sep a.writes b.writes ∧ Sep b.writes a.reads := by
  simp only [Access.Apart, Sep, Access.any]
  constructor
  · intro h; exact ⟨fun l x y => (h l).1 x (.inl y), fun l x y => (h l).1 x (.inr y), fun l x y => (h l).2 x (.inl y)⟩
  · rintro ⟨h1, h2, h3⟩ l
    exact ⟨fun x y => y.elim (h1 l x) (h2 l x), fun x y => y.elim (h3 l x) (fun y => h2 l y x)⟩

theorem Sep.or_left {r r' s : Loc → Prop} : Sep (fun l => r l ∨ r' l) s ↔ Sep r s ∧ Sep r' s := by
  simp only [Sep, or_imp, forall_and]
theorem Sep.or_right {r s s' : Loc → Prop} : Sep r (fun l => s l ∨ s' l) ↔ Sep r s ∧ Sep r s' := by
  simp only [Sep, not_or, imp_and, forall_and]
theorem Sep.and_left {c : Prop} {r s : Loc → Prop} : Sep (fun l => c ∧ r l) s ↔ (c → Sep r s) := by
  simp only [Sep, and_imp]; exact ⟨fun h c l => h l c, fun h l c => h c l⟩
theorem Sep.and_right {c : Prop} {r s : Loc → Prop} : Sep r (fun l => c ∧ s l) ↔ (c → Sep r s) := by
  simp only [Sep, not_and]; exact ⟨fun h c l r => h l r c, fun h l r c => h c l r⟩
theorem Sep.ex_left {ι : Sort u} {r : ι → Loc → Prop} {s : Loc → Prop} :
    Sep (fun l => ∃ i, r i l) s ↔ ∀ i, Sep (r i) s := by
  simp only [Sep, forall_exists_index]; exact ⟨fun h i l => h l i, fun h l i => h i l⟩
theorem Sep.ex_right {ι : Sort u} {r : Loc → Prop} {s : ι → Loc → Prop} :
    Sep r (fun l => ∃ i, s i l) ↔ ∀ i, Sep r (s i) := by
  simp only [Sep, not_exists]; exact ⟨fun h i l r => h l r i, fun h l r i => h i l r⟩
theorem Sep.none_left {s : Loc → Prop} : Sep (fun _ => False) s ↔ True := by simp [Sep]
theorem Sep.none_right {r : Loc → Prop} : Sep r (fun _ => False) ↔ True := by simp [Sep]
theorem Sep.symm {r s : Loc → Prop} (h : Sep r s) : Sep s r := fun l a b => h l b a
theorem Sep.ne {r s : Loc → Prop} (h : Sep r s) {a b : Loc} (ha : r a) (hb : s b) : ¬ a = b :=
  fun e => h a ha (e ▸ hb)
theorem Sep.ne' {r s : Loc → Prop} (h : Sep r s) {a b : Loc} (ha : r a) (hb : s b) : ¬ b = a :=
  fun e => h a ha (e ▸ hb)

section
variable {a b : Access} {r : Loc → Prop} {c : Prop} {ι : Type} {p : ι → Prop} {f : ι → Access}
theorem Access.lost_eq : a.Lost b =
    fun l => (a.writes l ∧ ¬ b.writes l) ∨ (a.reads l ∧ ¬ b.reads l) := rfl
theorem Scope.moved_eq {x : Scope} {w : World} : x.moved w =
    fun l => x.takes.any l ∨ (x.keeps x.start.seen).Lost (x.keeps w.seen) l := rfl
theorem Contract.moved_eq {c : Contract A B} {w w' : World} {a : A} : c.moved w a w' =
    fun l => (c.takes w.seen a).any l ∨ (c.keeps w.seen a).Lost (c.keeps w'.seen a) l := rfl
theorem Access.none_reads : Access.none.reads = fun _ => False := rfl
theorem Access.none_writes : Access.none.writes = fun _ => False := rfl
theorem Access.none_apart : Access.none.apart = True := rfl
theorem Access.read_reads : (Access.read r).reads = r := rfl
theorem Access.read_writes : (Access.read r).writes = fun _ => False := rfl
theorem Access.read_apart : (Access.read r).apart = True := rfl
theorem Access.write_reads : (Access.write r).reads = fun _ => False := rfl
theorem Access.write_writes : (Access.write r).writes = r := rfl
theorem Access.write_apart : (Access.write r).apart = True := rfl
theorem Access.both_reads : (a.both b).reads = fun l => a.reads l ∨ b.reads l := rfl
theorem Access.both_writes : (a.both b).writes = fun l => a.writes l ∨ b.writes l := rfl
theorem Access.both_apart : (a.both b).apart = (a.apart ∧ b.apart ∧ a.Apart b) := rfl
theorem Access.when_reads : (Access.when c a).reads = fun l => c ∧ a.reads l := rfl
theorem Access.when_writes : (Access.when c a).writes = fun l => c ∧ a.writes l := rfl
theorem Access.when_apart : (Access.when c a).apart = (c → a.apart) := rfl
theorem Access.each_reads : (Access.each p f).reads = fun l => ∃ i, p i ∧ (f i).reads l := rfl
theorem Access.each_writes : (Access.each p f).writes = fun l => ∃ i, p i ∧ (f i).writes l := rfl
theorem Access.each_apart : (Access.each p f).apart =
    ((∀ i, p i → (f i).apart) ∧ ∀ i j, p i → p j → i ≠ j → (f i).Apart (f j)) := rfl
end


-- A part of a slice lies in a larger one.
theorem Slice.region_mono {s : Slice α} {lo hi lo' hi' : Int} {l : Loc} (h : s.region lo hi l)
    (first : lo'.toNat ≤ lo.toNat) (last : hi.toNat ≤ hi'.toNat) : s.region lo' hi' l :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.2; omega⟩

theorem Slice.at_snd {s : Slice α} {i : Nat} : (s.at i).2 = s.offset + i := rfl

-- Positions of slices that lie apart.
theorem Slice.at_ne_at {s : Slice α} {t : Slice β} {i j : Nat}
    (h : s.id ≠ t.id ∨ s.offset + i ≠ t.offset + j) : (s.at i = t.at j) = False := by
  simp only [Slice.at, Prod.mk.injEq, eq_iff_iff, iff_false, not_and]; omega
theorem Slice.at_ne_ref {s : Slice α} {p : Ref β} {i j : Nat} (h : s.id ≠ p.id) :
    (s.at i = p.at j) = False := by simp [Slice.at, Ref.at, h]
theorem Ref.at_ne_slice {s : Slice α} {p : Ref β} {i j : Nat} (h : s.id ≠ p.id) :
    (p.at j = s.at i) = False := by simp [Slice.at, Ref.at, Ne.symm h]

theorem Slice.pair_ne_at {s : Slice α} {a b i : Nat} (h : a ≠ s.id) : ((a, b) = s.at i) = False := by
  simp [Slice.at, h]
theorem Slice.at_ne_pair {s : Slice α} {a b i : Nat} (h : s.id ≠ a) : (s.at i = (a, b)) = False := by
  simp [Slice.at, h]

theorem World.write_keeps_part {w : World} {l x : Loc} {v : Val} {q : Rat} (h : q ≤ w.own x) :
    q ≤ (w.write l v).own x := h
theorem World.alloc_keeps_part {w : World} {init : Nat → Val} {l : Loc} {q : Rat} (hv : w.valid)
    (pos : 0 < w.own l) (h : q ≤ w.own l) : q ≤ (w.alloc init).own l := by
  rw [World.alloc_own, if_neg (Nat.ne_of_lt (World.held hv pos))]; exact h

-- Regions of different objects, and different parts of one object.
theorem Ref.sep_id {p : Ref α} {p' : Ref β} (h : Sep p.region p'.region) (hp : p.nil = false)
    (hq : p'.nil = false) : p.id ≠ p'.id := fun e =>
  h (p.at 0) ⟨hp, rfl⟩ ⟨hq, e⟩

theorem Slice.sep_ranges {s : Slice α} {t : Slice β} {a b a' b' : Int}
    (h : Sep (s.region a b) (t.region a' b')) (hs : s.nil = false) (ht : t.nil = false) :
    s.id ≠ t.id ∨ b.toNat ≤ a.toNat ∨ b'.toNat ≤ a'.toNat ∨ s.offset + b.toNat ≤ t.offset + a'.toNat ∨
      t.offset + b'.toNat ≤ s.offset + a.toNat := by
  false_or_by_contra
  rename_i no
  simp only [not_or, Nat.not_le, Classical.not_not] at no
  obtain ⟨e, h1, h2, h3, h4⟩ := no
  refine h (s.id, max (s.offset + a.toNat) (t.offset + a'.toNat)) ⟨hs, rfl, ?_, ?_⟩ ⟨ht, e, ?_, ?_⟩ <;>
    dsimp only <;> omega

theorem Slice.sep_ref {s : Slice α} {p : Ref β} {a b : Int} (h : Sep (s.region a b) p.region)
    (hs : s.nil = false) (hp : p.nil = false) (lt : a.toNat < b.toNat) : s.id ≠ p.id := fun e =>
  h (s.at a.toNat) ⟨hs, rfl, by simp [Slice.at], by simp [Slice.at]; omega⟩ ⟨hp, e⟩

end GV.Mem

namespace GV.Mem

/-! ## Owned values

An owning definition relates the memory below a reference to a mathematical
value. It lists the locations that belong to the value, such as all nodes of a
linked list. `none` means that memory doesn't have this shape: the recursion
doesn't end, two parts overlap or a needed value is undefined. -/

abbrev Owned (α : Type) := Option (α × (Loc → Prop) × Nat)

namespace Owned

def ok (q : Owned α) : Prop := q.isSome = true
def region (q : Owned α) (l : Loc) : Prop := ∃ p, q = some p ∧ p.2.1 l
def val [Inhabited α] (q : Owned α) : α := (q.map Prod.fst).getD default
-- How many nodes belong to the value. A part has fewer than the whole.
def size (q : Owned α) : Nat := (q.map (·.2.2)).getD 0

-- The permissions for an owned value. Its parts never overlap.
def writes (q : Owned α) : Access := ⟨fun _ => False, q.region, q.ok⟩
def reads (q : Owned α) : Access := ⟨q.region, fun _ => False, q.ok⟩

open scoped Classical in
-- Reading the value needs a share of everything that belongs to it.
noncomputable def value [Inhabited α] (w : World) (q : Owned α) : Expr α :=
  .guard (q.ok ∧ ∀ l, q.region l → 0 < w.own l) q.val

open scoped Classical in
-- The size as a measure for recursive calls and loops.
noncomputable def count (w : World) (q : Owned α) : Expr Int :=
  .guard (q.ok ∧ ∀ l, q.region l → 0 < w.own l) (Int.ofNat q.size)

-- The part of memory that a definition owns so far. It can't read the rest, so
-- its value depends on nothing else.
noncomputable def part (h : Loc → Val) (K : Loc → Prop) : World :=
  open scoped Classical in
  ⟨fun l => if K l then 1 else 0, fun l => if K l then h l else .none, 0, fun _ n => n⟩

/-! The steps of a definition. `K` is what it owns so far, in `n` nodes. -/

abbrev Step (α : Type) := (Loc → Prop) → Nat → Owned α

def done (x : α) : Step α := fun K n => some (x, K, n)
open scoped Classical in
noncomputable def ask (h : Loc → Val) (e : World → Expr β) (k : β → Step α) : Step α := fun K n =>
  if safe (e (part h K)) then k (eval (e (part h K))) K n else none
open scoped Classical in
noncomputable def owns (r : Loc → Prop) (k : Step α) : Step α := fun K n =>
  if ∀ l, K l → ¬ r l then k (fun l => K l ∨ r l) (n + 1) else none
open scoped Classical in
noncomputable def sub (q : Owned β) (k : β → Step α) : Step α := fun K n =>
  q.bind fun p => if ∀ l, K l → ¬ p.2.1 l then k p.1 (fun l => K l ∨ p.2.1 l) (n + p.2.2) else none
def start (k : Step α) : Owned α := k (fun _ => False) 0

/-! ### What a definition finds -/

def Is (q : Owned α) (x : α) (R : Loc → Prop) (n : Nat) : Prop := q = some (x, R, n)

theorem ok_iff {q : Owned α} : q.ok ↔ ∃ x R n, q.Is x R n := by
  cases q <;> simp [ok, Is, Prod.ext_iff]
theorem Is.val [Inhabited α] {q : Owned α} (h : q.Is x R n) : q.val = x := by rw [h]; rfl
theorem Is.region {q : Owned α} (h : q.Is x R n) : q.region = R := by
  rw [h]; funext l; simp [Owned.region]
theorem Is.size {q : Owned α} (h : q.Is x R n) : q.size = n := by rw [h]; rfl
theorem Is.ok {q : Owned α} (h : q.Is x R n) : q.ok := by rw [h]; rfl
theorem ok.is [Inhabited α] {q : Owned α} (h : q.ok) : q.Is q.val q.region q.size := by
  obtain ⟨x, R, n, h⟩ := ok_iff.1 h
  rw [h.val, h.region, h.size]; exact h
theorem region_ok {q : Owned α} (h : q.region l) : q.ok := by obtain ⟨p, rfl, _⟩ := h; rfl

theorem is_start {k : Step α} : (start k).Is x R n ↔ Is (k (fun _ => False) 0) x R n := Iff.rfl
theorem is_done {y : α} : Is (done y K m) x R n ↔ x = y ∧ R = K ∧ n = m := by
  simp [Is, done, eq_comm]
theorem is_ask {e : World → Expr β} {k : β → Step α} :
    Is (ask h e k K m) x R n ↔ safe (e (part h K)) ∧ Is (k (eval (e (part h K))) K m) x R n := by
  unfold ask Is; split <;> simp_all
theorem is_owns {r : Loc → Prop} {k : Step α} :
    Is (owns r k K m) x R n ↔ Sep K r ∧ Is (k (fun l => K l ∨ r l) (m + 1)) x R n := by
  unfold owns Is Sep; split <;> rename_i c
  · exact ⟨fun i => ⟨c, i⟩, fun i => i.2⟩
  · exact ⟨nofun, fun i => absurd i.1 c⟩
theorem is_sub [Inhabited β] {q : Owned β} {k : β → Step α} :
    Is (sub q k K m) x R n ↔
      q.ok ∧ Sep K q.region ∧ Is (k q.val (fun l => K l ∨ q.region l) (m + q.size)) x R n := by
  cases q with
  | none => simp [Is, sub, ok]
  | some p =>
    have e : Owned.region (some p) = p.2.1 := by funext l; simp [Owned.region]
    simp only [Is, sub, ok, Sep, e, Owned.val, Owned.size, Option.bind_some, Option.isSome_some, Option.map_some, Option.getD_some]
    split <;> rename_i c
    · exact ⟨fun i => ⟨trivial, c, i⟩, fun i => i.2.2⟩
    · exact ⟨nofun, fun i => absurd i.2.1 c⟩
theorem is_if {c : Prop} [Decidable c] {a b : Step α} :
    Is ((if c then a else b) K m) x R n ↔ (c → Is (a K m) x R n) ∧ (¬ c → Is (b K m) x R n) := by
  split <;> simp_all

@[simp] theorem part_own {h : Loc → Val} : 0 < (part h K).own l ↔ K l := by
  unfold part; by_cases k : K l <;> simp [k]; exact of_eq_true one_pos
@[simp] theorem part_heap {h : Loc → Val} (k : K l) : (part h K).heap l = h l := by simp [part, k]
theorem part_same {h h' : Loc → Val} (same : ∀ l, K l → h' l = h l) : part h' K = part h K := by
  unfold part; congr 1; funext l; split <;> simp_all

/-! ### Recursion

A definition denotes the least fixed point of its body. -/

theorem le_iff {a b : Owned α} : Lean.Order.PartialOrder.rel a b ↔ a = none ∨ a = b := by
  constructor
  · intro h; cases h with
    | bot => exact .inl rfl
    | refl => exact .inr rfl
  · rintro (rfl | rfl)
    · exact Lean.Order.FlatOrder.rel.bot
    · exact Lean.Order.FlatOrder.rel.refl

section
open Lean.Order
variable {γ : Type u} [PartialOrder γ]
@[partial_fixpoint_monotone] theorem mono_start {k : γ → Step α} (hk : monotone k) : monotone fun x => start (k x) :=
  fun a b hab => hk a b hab _ _
@[partial_fixpoint_monotone] theorem mono_ask {e : World → Expr β} {k : γ → β → Step α}
    (hk : monotone k) : monotone fun x => ask h e (k x) := by
  intro a b hab K n
  simp only [ask]; split
  · exact hk a b hab _ K n
  · exact PartialOrder.rel_refl
@[partial_fixpoint_monotone] theorem mono_owns {r : Loc → Prop} {k : γ → Step α}
    (hk : monotone k) : monotone fun x => owns r (k x) := by
  intro a b hab K n
  simp only [owns]; split
  · exact hk a b hab _ _
  · exact PartialOrder.rel_refl
@[partial_fixpoint_monotone] theorem mono_sub {q : γ → Owned β} {k : γ → β → Step α}
    (hq : monotone q) (hk : monotone k) : monotone fun x => sub (q x) (k x) := by
  intro a b hab K n
  rcases le_iff.1 (hq a b hab) with e | e
  · exact le_iff.2 (.inl (by simp only [sub, e, Option.bind_none]))
  · simp only [sub, e]
    cases q b with
    | none => exact PartialOrder.rel_refl
    | some p =>
      simp only [Option.bind_some]
      split
      · exact hk a b hab _ _ _
      · exact PartialOrder.rel_refl
end

/-! ### Framing

A value stays the same if its locations do. -/

def Kept (h h' : Loc → Val) (a b : Step α) : Prop :=
  ∀ K m x R n, Is (a K m) x R n → (∀ l, R l → h' l = h l) → (∀ l, K l → R l) ∧ Is (b K m) x R n

theorem kept_done {y : α} : Kept h h' (done y) (done y) := by
  intro K m x R n i _; exact ⟨fun l k => by rw [(is_done.1 i).2.1]; exact k, i⟩
theorem kept_ask {e : World → Expr β} {k k' : β → Step α} (hk : ∀ y, Kept h h' (k y) (k' y)) :
    Kept h h' (ask h e k) (ask h' e k') := by
  intro K m x R n i same
  rw [is_ask] at i
  have r := hk _ K m x R n i.2 same
  rw [is_ask, part_same fun l k => same l (r.1 l k)]
  exact ⟨r.1, i.1, r.2⟩
theorem kept_owns {r : Loc → Prop} {k k' : Step α} (hk : Kept h h' k k') : Kept h h' (owns r k) (owns r k') := by
  intro K m x R n i same
  rw [is_owns] at i ⊢
  have r := hk _ _ x R n i.2 same
  exact ⟨fun l k => r.1 l (.inl k), i.1, r.2⟩
theorem kept_sub {q q' : Owned β} {k k' : β → Step α}
    (hq : ∀ x R n, q.Is x R n → (∀ l, R l → h' l = h l) → q'.Is x R n)
    (hk : ∀ y, Kept h h' (k y) (k' y)) : Kept h h' (sub q k) (sub q' k') := by
  intro K m x R n i same
  cases e : q with
  | none => simp [e, sub, Is] at i
  | some p =>
    simp only [e, sub, Is, Option.bind_some] at i
    split at i
    · rename_i s
      have r := hk _ _ _ x R n i same
      have e' : q' = some p := hq p.1 p.2.1 p.2.2 e fun l hl => same l (r.1 l (.inr hl))
      refine ⟨fun l k => r.1 l (.inl k), ?_⟩
      simp only [e', sub, Is, Option.bind_some, if_pos s]; exact r.2
    · cases i
theorem kept_if {c : Prop} [Decidable c] {a b a' b' : Step α} (ha : Kept h h' a a') (hb : Kept h h' b b') :
    Kept h h' (if c then a else b) (if c then a' else b') := by split <;> assumption
theorem kept_start {k k' : Step α} (hk : Kept h h' k k') :
    ∀ x R n, (start k).Is x R n → (∀ l, R l → h' l = h l) → (start k').Is x R n :=
  fun x R n i same => (hk _ _ x R n i same).2

-- The form of the framing theorem that the proofs use.
theorem keep [Inhabited α] {h h' : Loc → Val} {q q' : Owned α} (f : ∀ x R n, q.Is x R n → (∀ l, R l → h' l = h l) → q'.Is x R n)
    (o : q.ok) (same : ∀ l, q.region l → h' l = h l) : q' = q := by
  have := f _ _ _ o.is same
  rw [this]; exact o.is.symm

-- What one step of a definition says about `q`: when it is defined, and its
-- value, locations and size.
theorem step [Inhabited α] {q : Owned α} {S : Prop} {V : α} {W : Loc → Prop} {N : Nat}
    (h : ∀ x R n, q.Is x R n ↔ S ∧ x = V ∧ R = W ∧ n = N) :
    (q.ok ↔ S) ∧ (q.ok → q.val = V ∧ (∀ l, q.region l ↔ W l) ∧ q.size = N) := by
  constructor
  · constructor
    · intro o; exact ((h _ _ _).1 o.is).1
    · intro s; exact ((h V W N).2 ⟨s, rfl, rfl, rfl⟩).ok
  · intro o; have := ((h _ _ _).1 o.is).2; exact ⟨this.1, fun l => by rw [this.2.1], this.2.2⟩

theorem writes_reads {q : Owned α} : q.writes.reads = fun _ => False := rfl
theorem writes_writes {q : Owned α} : q.writes.writes = q.region := rfl
theorem writes_apart {q : Owned α} : q.writes.apart = q.ok := rfl
theorem reads_reads {q : Owned α} : q.reads.reads = q.region := rfl
theorem reads_writes {q : Owned α} : q.reads.writes = fun _ => False := rfl
theorem reads_apart {q : Owned α} : q.reads.apart = q.ok := rfl


theorem keep_write [Inhabited α] {q : (Loc → Val) → Owned α}
    (f : ∀ h h' x R n, (q h).Is x R n → (∀ l, R l → h' l = h l) → (q h').Is x R n) {w : World} {l : Loc} {v : Val}
    (o : (q w.heap).ok) (out : ¬ (q w.heap).region l) : q (w.write l v).heap = q w.heap :=
  keep (f _ _) o fun k hk => by
    have : k ≠ l := fun e => out (e ▸ hk)
    simp [World.write, this]
theorem keep_alloc [Inhabited α] {q : (Loc → Val) → Owned α}
    (f : ∀ h h' x R n, (q h).Is x R n → (∀ l, R l → h' l = h l) → (q h').Is x R n) {w : World} {init : Nat → Val}
    (v : w.valid) (o : (q w.heap).ok) (held : ∀ l, (q w.heap).region l → 0 < w.own l) :
    q (w.alloc init).heap = q w.heap :=
  keep (f _ _) o fun k hk => by
    have := World.held v (held k hk)
    simp [World.alloc, Nat.ne_of_lt this]
theorem keep_frame [Inhabited α] {q : (Loc → Val) → Owned α}
    (f : ∀ h h' x R n, (q h).Is x R n → (∀ l, R l → h' l = h l) → (q h').Is x R n) {r m : Loc → Prop} {w w' : World}
    (fr : Frame r m w w') (v : w.valid) (o : (q w.heap).ok) (held : ∀ l, (q w.heap).region l → 0 < w.own l)
    (out : ∀ l, (q w.heap).region l → ¬ r l) : q w'.heap = q w.heap :=
  keep (f _ _) o fun k hk => (fr.2.2 k (World.held v (held k hk))).2 (out k hk)

theorem at_eq {p : Ref α} {i j : Nat} : p.at i = p.at j ↔ i = j := by simp [Ref.at]
theorem region_at {p : Ref α} {i : Nat} (h : p.nil = false) : p.region (p.at i) := ⟨h, rfl⟩
theorem region_id {p : Ref α} {l : Loc} : p.region l ↔ p.nil = false ∧ l.1 = p.id := Iff.rfl
theorem at_id {p : Ref α} {i : Nat} : (p.at i).1 = p.id := rfl
theorem heap_write {w : World} {k l : Loc} {v : Val} : (w.write k v).heap l = if l = k then v else w.heap l := rfl
theorem own_write {w : World} {k l : Loc} {v : Val} : (w.write k v).own l = w.own l := rfl
theorem next_write {w : World} {k : Loc} {v : Val} : (w.write k v).next = w.next := rfl
theorem full_iff {w : World} {l : Loc} : w.full l ↔ w.own l = 1 := Iff.rfl
theorem heap_alloc {w : World} {init : Nat → Val} {l : Loc} :
    (w.alloc init).heap l = if l.1 = w.next then init l.2 else w.heap l := rfl
theorem own_alloc {w : World} {init : Nat → Val} {l : Loc} :
    (w.alloc init).own l = if l.1 = w.next then 1 else w.own l := rfl
theorem next_alloc {w : World} {init : Nat → Val} : (w.alloc init).next = w.next + 1 := rfl
theorem frame_own {r m : Loc → Prop} {w w' : World} (f : Frame r m w w') {l : Loc} (v : w.valid) (held : 0 < w.own l) (out : ¬ m l) :
    w'.own l = w.own l := (f.2.2 l (World.held v held)).1 out
theorem frame_heap {r m : Loc → Prop} {w w' : World} (f : Frame r m w w') {l : Loc} (v : w.valid) (held : 0 < w.own l) (out : ¬ r l) :
    w'.heap l = w.heap l := (f.2.2 l (World.held v held)).2 out

theorem held_old {w : World} {l : Loc} (v : w.valid) : 0 < w.own l → l.1 < w.next := fun h => World.held v h
grind_pattern held_old => w.valid, w.own l
theorem has_mem {l : List α} {d v : α} : (∃ i, i < l.length ∧ l.getD i d = v) ↔ v ∈ l := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, h, e⟩; exact ⟨i, h, by simpa [List.getD, h] using e⟩
  · rintro ⟨i, h, e⟩; exact ⟨i, h, by simpa [List.getD, h] using e⟩
theorem not_mem {l : List α} {d v : α} : (∀ i, i < l.length → ¬ l.getD i d = v) ↔ ¬ v ∈ l := by
  rw [← has_mem (d := d)]; simp
theorem all_mem {l : List α} {d : α} {P : α → Prop} : (∀ i, i < l.length → P (l.getD i d)) ↔ ∀ x, x ∈ l → P x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, e⟩ := has_mem (d := d) |>.2 hx
    exact e ▸ h i hi
  · exact fun h i hi => h _ (has_mem.1 ⟨i, hi, rfl⟩)
theorem all_pairs {l : List α} {d : α} {R : α → α → Prop} :
    (∀ i, i < l.length → ∀ j, j < i → R (l.getD j d) (l.getD i d)) ↔ l.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h j i hj hi lt
    simpa [List.getD, hj, hi] using h i hi j lt
  · intro h i hi j lt
    have hj : j < l.length := by omega
    simpa [List.getD, hj, hi] using h j i hj hi lt
theorem new_id {i : Nat} : (Ref.new α i).id = i := rfl
theorem new_nil {i : Nat} : (Ref.new α i).nil = false := rfl
theorem full_write {w : World} {k l : Loc} {v : Val} : (w.write k v).full l ↔ w.full l := Iff.rfl
theorem frame_next {r m : Loc → Prop} {w w' : World} (f : Frame r m w w') : w.next ≤ w'.next := f.1
theorem cells_at {init : List Val} {w : World} {i : Nat} : cells init w i = init.getD i .none := rfl
grind_pattern region_at => p.at i
theorem ordered (a b : BitVec n) : a = b ∨ a.toInt < b.toInt ∨ b.toInt < a.toInt := by
  by_cases h : a = b
  · exact .inl h
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.eq_of_toInt_eq e)
    omega
theorem write_valid {w : World} {k : Loc} {v : Val} : (w.write k v).valid ↔ w.valid := Iff.rfl
theorem alloc_valid {w : World} {init : Nat → Val} (h : w.valid) : (w.alloc init).valid := valid_alloc init h
grind_pattern alloc_valid => w.alloc init, w.valid

end Owned
end GV.Mem

/-! ## Proof automation -/

section
open GV GV.Mem
open Lean Meta Elab Tactic

namespace GV.Mem

private def userDecls : MetaM (List LocalDecl) := do
  return (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)

-- Turn each whole-slice read borrow into `∀ i, i < s.size → 0 < w.own (s.at i)`.
partial def sharesOf (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
  let t := (← instantiateMVars (← inferType h)).consumeMData
  if t.isAppOfArity ``And 2 then
    let g ← sharesOf g (← mkAppM ``And.left #[h])
    return ← sharesOf g (← mkAppM ``And.right #[h])
  try
    let proof ← mkAppM ``Slice.reads_whole #[h]
    return (← g.note `share proof).2
  catch _ =>
  try
    let proof ← mkAppM ``Slice.writes_whole #[h]
    return (← g.note `whole proof).2
  catch _ =>
  try
    let proof ← mkAppM ``Slice.view_share #[h]
    return (← g.note `view proof).2
  catch _ =>
  try
    let proof ← mkAppM ``Dict.reads_at #[h]
    return (← g.note `mapShare proof).2
  catch _ =>
  try
    let proof ← mkAppM ``Ref.reads_slots #[h]
    return (← g.note `refShare proof).2
  catch _ =>
  try
    let proof ← mkAppM ``Ref.writes_slots #[h]
    return (← g.note `refWhole proof).2
  catch _ => return g

elab "go_mem_shares " h:ident : tactic => liftMetaTactic1 fun g => g.withContext do
  let some d := (← getLCtx).findFromUserName? h.getId | failure
  sharesOf g (.fvar d.fvarId)

-- Name the latest frame `frame`, and record that each nonempty slice with a
-- read share belongs to an object that exists in the frame's entry world.
elab "go_mem_frame" : tactic => liftMetaTactic1 fun g => g.withContext do
  let decls ← userDecls
  let some hF := decls.reverse.find? (fun d => d.type.consumeMData.isAppOfArity ``Frame 3) | failure
  let start := (← instantiateMVars hF.type).consumeMData.getArg! 1
  let some v ← decls.findM? (fun d => do
      let dt := (← instantiateMVars d.type).consumeMData
      if dt.isAppOfArity ``World.valid 1 then isDefEq dt.appArg! start else return false) | failure
  let (_, g) ← g.note `frame (.fvar hF.fvarId)
  let mut goal := g
  for s in decls do
    let st := (← instantiateMVars s.type).consumeMData
    let .forallE _ _ (.forallE _ lt _ _) _ := st | continue
    unless lt.isAppOfArity ``LT.lt 4 do continue
    let sz := lt.getArg! 3
    unless sz.isAppOfArity ``Slice.size 2 && !sz.hasLooseBVars do continue
    let pos ← mkAppM ``LT.lt #[mkNatLit 0, sz]
    let some hp ← decls.findM? (fun d => withReducible (isDefEq d.type pos)) | continue
    try
      let hId ← mkAppM ``Slice.exists_of_share #[.fvar v.fvarId, .fvar s.fvarId, .fvar hp.fvarId]
      goal := (← goal.note `exists hId).2
    catch _ => continue
  return goal

-- Split every tuple in scope into its components, so that equations
-- between components can be substituted.
partial def casesProds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    -- Locations stay whole: contracts quantify over them.
    if (← instantiateMVars d.type).consumeMData.isConstOf ``GV.Loc then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``Prod 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← casesProds gs[0].mvarId
  return g

elab "go_mem_cases" : tactic => liftMetaTactic1 fun g => casesProds g

-- Split the input tuple with the names carried by the typed translation.
-- This only chooses local names; missing metadata leaves the goal alone.
partial def nameInputs (g : MVarId) (args : FVarId) (names : Lean.Expr) : MetaM MVarId :=
  g.withContext do
    let names ← whnf names
    unless names.isAppOfArity ``List.cons 3 do return g
    let some name := getStringValue? (names.getArg! 1) | return g
    let t ← whnf (← args.getType)
    unless t.isAppOfArity ``Prod 2 do return g
    let name := (← getLCtx).getUnusedName (Name.mkSimple name)
    let gs ← g.cases args #[{ varNames := [name, `remainingArgs] }]
    unless gs.size == 1 do return g
    let some subgoal := gs[0]? | return g
    let some tail := subgoal.fields[1]? | return subgoal.mvarId
    let .fvar tail := tail | return subgoal.mvarId
    nameInputs subgoal.mvarId tail (names.getArg! 2)

-- Split existentials and conjunctions of one hypothesis.
partial def casesFacts (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← whnfR (← instantiateMVars (← h.getType))
  unless t.isAppOfArity ``Exists 2 || t.isAppOfArity ``And 2 do return g
  let gs ← g.cases h
  let some s := gs[0]? | return g
  if gs.size != 1 then return g
  let mut goal := s.mvarId
  for f in s.fields.reverse do
    if let .fvar id := f then goal ← casesFacts goal id
  return goal

namespace Tactics

-- Every closed `Slice.at` application inside a term, also below
-- projections such as `.fst`.
partial def slicePositions (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let acc := if e.isAppOfArity ``Slice.at 3 && !e.hasLooseBVars then acc.push e else acc
  match e with
  | .app f a => slicePositions a (slicePositions f acc)
  | .mdata _ b => slicePositions b acc
  | .proj _ _ b => slicePositions b acc
  | .lam _ t b _ | .forallE _ t b _ => slicePositions b (slicePositions t acc)
  | .letE _ t v b _ => slicePositions b (slicePositions v (slicePositions t acc))
  | _ => acc

-- State `s.fits` for every slice whose size occurs in scope.
elab "go_mem_bounds" : tactic => liftMetaTactic1 fun g => g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  let grows ← IO.mkRef ({} : Lean.ExprSet)
  let collect (e : Lean.Expr) := e.forEach fun t => do
    if (t.isAppOfArity ``Slice.size 2 || t.isAppOfArity ``Slice.capacity 2) && !t.hasLooseBVars then
      slices.modify (·.insert t.appArg!)
    if t.isAppOfArity ``grown 4 && !t.hasLooseBVars then
      grows.modify (·.insert t)
  collect (← g.getType)
  for h in ← getLCtx do
    unless h.isImplementationDetail do collect h.type
  let mut goal := g
  for s in ← slices.get do
    let proof ← mkAppM ``Slice.fits #[s]
    let fact ← inferType proof
    unless (← getLCtx).any fun h => h.type == fact do
      goal := (← goal.note `fits proof).2
  -- A grown backing holds the new length and fits a word.
  for t in ← grows.get do
    let proof ← mkAppM ``grown_bounds #[t.getArg! 1, t.getArg! 2, t.getArg! 3]
    let fact ← inferType proof
    unless (← getLCtx).any fun h => h.type == fact do
      goal := (← goal.note `grows proof).2
  return goal


/-! ### Inspecting open goals

These tactics only print. They help to work on an open proof one goal at
a time without reading every context in full. Keep them out of saved
proofs. -/

-- One line per term: newlines and repeated spaces collapse, long terms are
-- cut.
def compact (e : Lean.Expr) (width : Nat := 160) : MetaM String := do
  let text := toString (← ppExpr e)
  let words := (text.split (fun c => c == ' ' || c == '\n')).filter (· ≠ "")
  let line := " ".intercalate words
  return if line.length ≤ width then line else (line.take width) ++ " …"

-- `go_mem_goals` lists each open goal by index with its target.
elab "go_mem_goals" : tactic => do
  let goals ← getUnsolvedGoals
  let mut lines := #[s!"{goals.length} goals"]
  for (g, i) in goals.zipIdx do
    let t ← g.withContext do compact (← instantiateMVars (← g.getType))
    let tag ← g.getTag
    let tag := if tag.isAnonymous || tag.hasMacroScopes then "" else s!"{tag.eraseMacroScopes}: "
    lines := lines.push s!"[{i + 1}] {tag}{t}"
  logInfo ("\n".intercalate lines.toList)

-- `go_mem_tags` lists the open goals by name only, one line for all, as a
-- short overview after `go_mem_vcs`.
elab "go_mem_tags" : tactic => do
  let goals ← getUnsolvedGoals
  let tags ← goals.mapM fun g => do
    let tag ← g.getTag
    return if tag.isAnonymous || tag.hasMacroScopes then "_" else tag.eraseMacroScopes.toString
  logInfo s!"{goals.length} goals: {" ".intercalate tags}"

-- `go_mem_goal i` shows goal `i` with the hypotheses that mention a
-- variable of its target, and counts the others.
elab "go_mem_goal " n:num : tactic => do
  let goals ← getUnsolvedGoals
  let some g := goals[n.getNat - 1]? | throwError "there are {goals.length} goals"
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let vars := (Lean.collectFVars {} target).fvarIds
    let mut lines := #[]
    let mut hidden := 0
    for d in ← userDecls do
      let t ← instantiateMVars d.type
      let mentions := (Lean.collectFVars {} t).fvarIds.any vars.contains
      if vars.contains d.fvarId || mentions then
        let name := if d.userName.hasMacroScopes then s!"{d.userName.eraseMacroScopes}✝"
          else toString d.userName
        lines := lines.push s!"{name} : {← compact t 240}"
      else
        hidden := hidden + 1
    lines := lines.push s!"⊢ {← compact target 240}"
    lines := lines.push s!"({hidden} unrelated hypotheses hidden)"
    logInfo ("\n".intercalate lines.toList)

-- `go_mem_names` gives each inaccessible or shadowed local of every goal a
-- short name a step can use: slices `s1`, worlds `w1`, frames `fr1`, other
-- data `x1` and facts `h1`, numbered per goal in context order.
elab "go_mem_names" : tactic => do
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    let mut g := g
    let decls ← g.withContext userDecls
    let mut counts : Std.HashMap String Nat := {}
    for (d, i) in decls.zipIdx do
      let shadowed := (decls.drop (i + 1)).any (·.userName == d.userName)
      unless d.userName.hasMacroScopes || shadowed do continue
      let t ← g.withContext do whnfR (← instantiateMVars d.type)
      let pre ← g.withContext do
        if (← isProp t) then
          return if t.isAppOf ``Frame then "fr" else "h"
        else if t.isAppOf ``Slice then return "s"
        else if t.isConstOf ``World then return "w"
        else return "x"
      let k := counts.getD pre 0 + 1
      counts := counts.insert pre k
      g ← g.rename d.fvarId (Name.mkSimple s!"{pre}{k}")
    out := out.push g
  setGoals out.toList

-- `go_mem_pick i` moves goal `i` to the front.
elab "go_mem_pick " n:num : tactic => do
  let goals ← getUnsolvedGoals
  let some g := goals[n.getNat - 1]? | throwError "there are {goals.length} goals"
  setGoals (g :: goals.filter (· != g))

end Tactics
end GV.Mem

end

/-! ## Verification conditions as named goals

`go_mem_vcs program` states one goal per verification condition and does no
search. It walks the program's commands, splits conjunctions and names each
goal by where it comes from: `store1.share`, `Push2.pre1`, `loop1.inv2`,
`if1_then.ensures1`. Numbers count commands of one kind in program order, so a
name stays the same while the code before it keeps its shape. Hypotheses are
named the same way: `requires`, `reads`, `writes`, `Push2_ens1`, `Push2_frame`,
`loop1_inv2`, `if1`, `store1_world_def`. Each goal and hypothesis is simplified
only by evaluating the expression layer, so a proof script works on readable
terms and pays only for the steps it uses.
-/
section
open GV GV.Mem
open Lean Meta Elab Tactic

register_option goverify.joinBranches : Bool := {
  defValue := false
  descr := "share the continuation of branches assigning one local in go_mem_vcs"
}

namespace GV.Mem.Vcs

theorem region_default {α} [Inhabited α] {lo hi : Int} {l : Loc} : (default : Slice α).region lo hi l ↔ False := by
  simp [Slice.region]

theorem ref_default {α} : (default : Ref α).region = fun _ => False := by
  funext l; simp [Ref.region, default]
theorem ref_default_nil {α} : (default : Ref α).nil = true := rfl

abbrev VcM := StateRefT (Std.HashMap String Nat) TacticM

attribute [go_mem_norm_simp]
  GV.claim GV.safe GV.eval GV.lift1 GV.lift2 GV.safe_both GV.eval_both GV.claim_both
  GV.safe_either GV.eval_either GV.Mem.Mem.dec_enc Bool.and_eq_true
  decide_eq_true_eq beq_iff_eq true_and and_true implies_true true_implies forall_const
  or_false false_or GV.Mem.read GV.Mem.Slice.default_size GV.Mem.Slice.default_capacity
  GV.Mem.Slice.default_nil GV.Mem.Slice.default_offset GV.Mem.Vcs.region_default GV.Mem.Vcs.ref_default
  GV.Mem.Vcs.ref_default_nil false_implies
  Int.toNat_zero Bool.not_eq_false' Bool.not_not ge_iff_le gt_iff_lt Int.ofNat_eq_coe
  Int.toNat_natCast GV.word_zero GV.word_one BitVec.toInt_zero GV.Mem.element GV.Mem.elements
  GV.indices GV.every GV.range GV.between GV.integers GV.naturals GV.span GV.items GV.members GV.seqAt GV.seqSlice GV.seqWith
  GV.Mem.contents GV.Mem.dictContents GV.Mem.Slice.same_iff GV.Mem.Slice.differ_iff
  GV.Mem.Ref.same_iff GV.Mem.Ref.differ_iff
  GV.SetOf.mem_of GV.SetOf.mem_add GV.SetOf.mem_inter GV.SetOf.mem_sub GV.SetOf.subset
  GV.SetOf.eq_iff GV.Mem.Slice.contents_eq GV.Mem.Slice.eq_contents GV.Mem.Slice.nth_contents
  GV.Mem.Slice.mem_contents GV.Mem.Slice.length_contents GV.nth_set GV.nth_append GV.nth_cons
  GV.nth_nil GV.nth_take GV.nth_drop GV.some_getD_append GV.Mem.Slice.some_getD_contents
  List.length_set List.length_append List.length_cons
  List.length_nil List.length_take List.length_drop 
  not_exists not_and true_eq_decide_iff false_eq_decide_iff
  beq_eq_false_iff_ne ne_eq List.drop_zero List.mem_cons List.not_mem_nil
  GV.MultisetOf.count_of GV.MultisetOf.count_add GV.MultisetOf.count_sub
  GV.MultisetOf.count_inter GV.MultisetOf.mem_iff GV.MultisetOf.subset GV.MultisetOf.size_of
  GV.DictOf.get_empty GV.DictOf.get_update GV.DictOf.mem_iff GV.DictOf.mem_keys GV.DictOf.getOr
  Bool.or_eq_true Bool.not_eq_true' decide_eq_false_iff_not Bool.and_eq_false_iff
  Classical.not_forall Classical.not_imp exists_prop
  GV.Mem.loadField GV.Mem.load GV.Mem.Ref.slot GV.Mem.Ref.get GV.Mem.loadAll GV.Mem.lookup
  GV.Mem.Fields.gather_prod GV.Mem.Fields.gather_unit
  ite_true ite_false Bool.false_eq_true GV.Mem.checkRegion GV.Mem.safe_subslice
  GV.Mem.safe_freshSlice GV.Mem.safe_appendCheck GV.concat GV.byteAt GV.byteSlice
  GV.Mem.Arr.at GV.Mem.Arr.put GV.Mem.Arr.length_items GV.Mem.Arr.getD_fill GV.Mem.Arr.getD_set
  GV.Mem.Iface.get GV.Mem.Iface.getD GV.Mem.Iface.is_of GV.Mem.Iface.isNone_of GV.Mem.Iface.dec_of GV.Mem.Iface.of_inj
  GV.Mem.Slice.as_id GV.Mem.Slice.as_offset GV.Mem.Slice.as_size GV.Mem.Slice.as_capacity GV.Mem.Slice.as_nil GV.Mem.Slice.as_at GV.Mem.Slice.as_region GV.Mem.Slice.as_as GV.Mem.Dict.as_nil GV.Mem.Dict.as_at GV.Mem.Dict.as_region
  GV.Mem.Dict.slot GV.Mem.Dict.length Bool.or_eq_false_iff GV.Mem.Ref.new_nil GV.Mem.Dict.new_nil GV.Mem.Dict.new_id GV.Mem.Dict.new_at GV.Mem.noEntries_apply
  GV.Mem.World.hold_heap GV.Mem.World.hold_own GV.Mem.World.hold_next
  GV.Mem.Dict.entries_hold GV.Mem.Dict.value_hold GV.Mem.Slice.contents_hold
  GV.Mem.World.seen_heap GV.Mem.World.seen_own GV.Mem.World.seen_next GV.Mem.one_pos
  GV.Mem.Contract.needs GV.Mem.Contract.returns GV.Mem.Contract.scope
  GV.Mem.Scope.needs GV.Mem.Scope.moved_eq GV.Mem.Contract.moved_eq GV.Mem.Access.lost_eq GV.Mem.Access.any GV.Mem.Access.Permits
  GV.Mem.Access.none_reads GV.Mem.Access.none_writes GV.Mem.Access.none_apart
  GV.Mem.Access.read_reads GV.Mem.Access.read_writes GV.Mem.Access.read_apart
  GV.Mem.Access.write_reads GV.Mem.Access.write_writes GV.Mem.Access.write_apart
  GV.Mem.Access.both_reads GV.Mem.Access.both_writes GV.Mem.Access.both_apart
  GV.Mem.Access.when_reads GV.Mem.Access.when_writes GV.Mem.Access.when_apart
  GV.Mem.Access.each_reads GV.Mem.Access.each_writes GV.Mem.Access.each_apart
  GV.Mem.Access.apart_iff GV.Mem.Sep.or_left GV.Mem.Sep.or_right GV.Mem.Sep.and_left
  GV.Mem.Sep.and_right GV.Mem.Sep.ex_left GV.Mem.Sep.ex_right GV.Mem.Sep.none_left
  GV.Mem.Sep.none_right and_false false_and and_not_self or_self
  GV.Mem.Owned.writes_reads GV.Mem.Owned.writes_writes GV.Mem.Owned.writes_apart GV.Mem.Owned.reads_reads GV.Mem.Owned.reads_writes GV.Mem.Owned.reads_apart GV.Mem.Owned.value GV.Mem.Owned.count
  GV.Mem.Contract.below

-- Whether a definition computes a number from one byte.
def isByteFunction (name : Name) : MetaM Bool := do
  let .forallE _ a b _ := (← getConstInfo name).type | return false
  let byte := mkApp (mkConst ``BitVec) (mkNatLit 8)
  unless b.isAppOfArity ``Expr 1 do return false
  return (← isDefEq a byte) && (b.getArg! 0).isAppOfArity ``BitVec 1

-- `go_mem_define d` tells the tactics how to treat the contract definition
-- `d`. The conditions show most definitions by their bodies. A number that
-- depends on one byte, such as the value of a digit, stays folded: its body
-- can be long, and `go_mem_byte` evaluates it for every byte. This needs a
-- proof that the definition is safe for every argument.
--
-- A caller and its callee can both state the same definition. Then the later
-- one is rewritten to the earlier one, so that their facts are about the same
-- term.
elab "go_mem_define " id:ident : command => do
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let safe := name ++ `safe
  let folded ← Lean.Elab.Command.liftTermElabM do
    unless ← isByteFunction name do return false
    let saved ← Lean.Elab.Term.saveState
    try
      let statement ← Lean.Elab.Term.elabType (← `(∀ b, GV.safe ($id b)))
      let proof ← mkFreshExprMVar statement
      let (rest, _) ← Lean.Elab.runTactic proof.mvarId!
        (← `(tactic| (intro b; simp only [$id:ident, go_helpers, go_mem_norm_simp, ↓reduceIte])))
      unless rest.isEmpty do return false
      addDecl (.thmDecl { name := safe, levelParams := [], type := ← instantiateMVars statement, value := ← instantiateMVars proof })
      return true
    catch _ =>
      saved.restore
      return false
  if folded then
    Lean.Elab.Command.elabCommand (← `(command| attribute [go_helpers] $(mkIdentFrom id safe)))
    let same ← Lean.Elab.Command.liftTermElabM do
      let some earlier ← getSimpExtension? `go_mem_folded | return false
      let type := (← getConstInfo name).type
      for other in (← earlier.getTheorems).toUnfold.toList do
        unless (← getConstInfo other).type == type && (← isDefEq (mkConst name) (mkConst other)) do continue
        let statement ← mkEq (mkConst name) (mkConst other)
        addDecl (.thmDecl { name := name ++ `same, levelParams := [], type := statement, value := ← mkEqRefl (mkConst other) })
        return true
      return false
    if same then
      Lean.Elab.Command.elabCommand (← `(command| attribute [go_helpers] $(mkIdentFrom id (name ++ `same))))
    else
      Lean.Elab.Command.elabCommand (← `(command| attribute [go_mem_folded] $id))
  else
    Lean.Elab.Command.elabCommand (← `(command| attribute [go_helpers] $id))

-- `go_mem_export m d…` gives the definitions `m.d` of a contract file, and the
-- rules that the commands here derive for each, their short names.
elab "go_mem_export " file:ident ids:ident+ : command => do
  for id in ids do
    let name := file.getId ++ id.getId
    discard <| Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id name))
    for suffix in [.anonymous, `safe, `nil, `cons, `nil_safe, `cons_safe, `zero, `succ, `zero_safe, `succ_safe] do
      if (← getEnv).contains (name ++ suffix) then
        modifyEnv fun env => addAlias env (id.getId ++ suffix) (name ++ suffix)

-- `go_mem_same d` relates the folded definition `d` to equal ones from other
-- contract files. All of them are rewritten to the one with the least name.
elab "go_mem_same " id:ident : command => do
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let rules ← Lean.Elab.Command.liftTermElabM do
    let some folded ← getSimpExtension? `go_mem_folded | return #[]
    let type := (← getConstInfo name).type
    let names := (← folded.getTheorems).toUnfold.toList
    unless names.contains name do return #[]
    let equal ← names.filterM fun other => do
      return (← getConstInfo other).type == type && (← isDefEq (mkConst name) (mkConst other))
    let least := equal.foldl (fun a b => if Name.lt b a then b else a) name
    let mut rules := #[]
    for other in equal do
      let rule := `same ++ other
      if other == least || (← getEnv).contains rule then continue
      addDecl (.thmDecl { name := rule, levelParams := [], type := ← mkEq (mkConst other) (mkConst least), value := ← mkEqRefl (mkConst least) })
      rules := rules.push rule
    return rules
  for rule in rules do
    Lean.Elab.Command.elabCommand (← `(command| attribute [go_helpers] $(mkIdent rule)))

theorem succ_ne_zero (n : Nat) : ((n : Int) + 1 = 0) = False := eq_false (by omega)
theorem one_le_succ (n : Nat) : (1 ≤ (n : Int) + 1) = True := eq_true (by omega)

-- `go_mem_recursive d i` gives a recursive definition rules for one step, if
-- argument `i`, which gets smaller, is a sequence or an integer:
--
-- * `d.nil` and `d.cons` for the value on `[]` and `x :: xs`, or `d.zero`
--   and `d.succ` for the value on `0` and `n + 1`,
-- * the same with `_safe` for when the definition is defined,
-- * `d.safe` if induction shows that it always is. An integer must be
--   nonnegative, and a function argument must be defined everywhere.
--
-- The tactics use these rules but never unfold the definition, which would
-- not end. Other facts about it need a lemma.
elab "go_mem_recursive " id:ident i:num : command => do
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let i := i.getNat
  let rules ← Lean.Elab.Command.liftTermElabM do
    let d := mkConst name
    let some unfold ← getUnfoldEqnFor? name (nonRec := true) | return #[]
    let mut thms ← getSimpTheorems
    for f in [``GV.eval, ``GV.safe, ``GV.seqAt, ``GV.seqSlice, ``GV.lift1, ``GV.lift2] do
      thms ← thms.addDeclToUnfold f
    for f in [``GV.smaller_pos, ``GV.smaller_safe, ``succ_ne_zero, ``one_le_succ] do
      thms ← thms.addConst f
    let mut sets := #[thms]
    for set in [`go_mem_norm_simp, `go_helpers] do
      if let some set ← getSimpExtension? set then sets := sets.push (← set.getTheorems)
    let ctx ← Simp.mkContext (simpTheorems := sets) (congrTheorems := ← getSimpCongrTheorems)
    let procs ← Simp.getSimprocs
    -- State what `f (d args)` is after one step.
    let step (suffix : String) (args : Array Lean.Expr) (extra : Array Lean.Expr) : MetaM (Array Name) := do
      let mut out := #[]
      for (f, kind) in [(``GV.eval, ""), (``GV.safe, "_safe")] do
        let lhs ← mkAppM f #[mkAppN d args]
        let opened ← mkCongrArg lhs.appFn! (mkAppN (mkConst unfold) args)
        let some (_, _, body) := (← inferType opened).eq? | continue
        let (r, _) ← simp body ctx #[procs]
        let proof ← mkEqTrans opened (← r.getProof)
        let rule := name ++ Name.mkSimple (suffix ++ kind)
        let type ← instantiateMVars (← mkForallFVars extra (← mkEq lhs r.expr))
        let value ← instantiateMVars (← mkLambdaFVars extra proof)
        addDecl (.thmDecl { name := rule, levelParams := [], type, value })
        out := out.push rule
      return out
    forallTelescopeReducing (← getConstInfo name).type fun args _ => do
      let some arg := args[i]? | return #[]
      let rest := args.eraseIdx! i
      let type ← whnf (← inferType arg)
      let mut rules := #[]
      let list := type.isAppOfArity ``List 1
      if list then
        rules := rules ++ (← step "nil" (args.set! i (← mkAppOptM ``List.nil #[type.appArg!])) rest)
        rules := rules ++ (← withLocalDeclD `x type.appArg! fun x => withLocalDeclD `xs type fun xs => do
          step "cons" (args.set! i (← mkAppM ``List.cons #[x, xs])) (#[x, xs] ++ rest))
      else if type.isConstOf ``Int then
        rules := rules ++ (← step "zero" (args.set! i (toExpr (0 : Int))) rest)
        rules := rules ++ (← withLocalDeclD `n (mkConst ``Nat) fun n => do
          let cast ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, n]
          step "succ" (args.set! i (← mkAppM ``HAdd.hAdd #[cast, toExpr (1 : Int)])) (#[n] ++ rest))
      else return #[]
      -- Prove `safe` by induction. Without a proof the rules above remain.
      -- Only `first` disables error recovery, which would leave a `sorry`.
      let saved ← Lean.Elab.Term.saveState
      try
        let mut hyps := #[]
        for a in rest do
          let t ← inferType a
          if t.isForall then
            let h ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``GV.safe #[mkAppN a xs])
            hyps := hyps.push h
        let wrap (body : Lean.Expr) : MetaM Lean.Expr := do
          mkForallFVars rest (hyps.foldr (fun h b => mkForall `defined .default h b) body)
        let ids := rules.map fun r => (mkIdent r : Ident)
        let whole ← mkAppM ``GV.safe #[mkAppN d args]
        let rule := name ++ `safe
        if list then
          let goal ← mkForallFVars #[arg] (← wrap whole)
          let proof ← mkFreshExprMVar goal
          let (left, _) ← Lean.Elab.runTactic proof.mvarId! (← `(tactic| first
            | (intro s; induction s with
              | nil => intros; first | assumption | (simp [$[$ids:ident],*, *]; done)
              | cons x xs ih => intros; simp only [$[$ids:ident],*]; simp +contextual [*])
            | fail))
          unless left.isEmpty && !(← instantiateMVars proof).hasSorry do throwError "open"
          addDecl (.thmDecl { name := rule, levelParams := [], type := ← instantiateMVars goal, value := ← instantiateMVars proof })
        else
          let nonneg ← mkAppM ``LE.le #[toExpr (0 : Int), arg]
          let goal ← mkForallFVars #[arg] (mkForall `nonnegative .default nonneg (← wrap whole))
          let proof ← mkFreshExprMVar goal
          let (left, _) ← Lean.Elab.runTactic proof.mvarId! (← `(tactic| first
            | (intro s h; obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le h; subst e; clear h; induction n with
              | zero => intros; (simp [$[$ids:ident],*, *]; done)
              | succ n ih => intros; simp only [Int.natCast_add, Int.cast_ofNat_Int, $[$ids:ident],*]; simp +contextual [*])
            | fail))
          unless left.isEmpty && !(← instantiateMVars proof).hasSorry do throwError "open"
          addDecl (.thmDecl { name := rule, levelParams := [], type := ← instantiateMVars goal, value := ← instantiateMVars proof })
        return rules.push rule
      catch _ =>
        saved.restore
        return rules
  for rule in rules do
    Lean.Elab.Command.elabCommand (← `(command| attribute [go_helpers, go_mem_lemmas] $(mkIdent (`_root_ ++ rule))))
  Lean.Elab.Command.elabCommand (← `(command| attribute [go_mem_recursion] $id))

initialize ownedExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }
initialize registerTraceClass `goverify.owned
-- Equations between owned values that an earlier condition of the same function
-- proved, as functions of the hypotheses they use.
initialize ownedProofs : IO.Ref (Std.HashMap Lean.Expr (Array Lean.Expr × Lean.Expr)) ← IO.mkRef {}
-- What a definition asks can rely on what it asked before.
theorem and_then {a a' b b' : Prop} (h : a = a') (k : a' → b = b') : (a ∧ b) = (a' ∧ b') := by
  subst h; exact propext ⟨fun x => ⟨x.1, k x.1 ▸ x.2⟩, fun x => ⟨x.1, k x.1 ▸ x.2⟩⟩
theorem not_if {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := if_neg h

-- The first choice that a definition makes: an `if` that no binder encloses.
def choice? (e : Lean.Expr) : Option Lean.Expr :=
  (e.find? fun t => t.isAppOfArity ``ite 5 && !t.hasLooseBVars) |>.map fun t => t.getArg! 1

elab "go_mem_owned " id:ident : command => do
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  Lean.Elab.Command.liftTermElabM do
    let d := mkConst name
    let some unfold ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation for {name}"
    ownedExt.add name
    -- one rule per path
    let mut thms ← getSimpTheorems
    for f in [``Owned.is_start, ``Owned.is_done, ``Owned.is_ask, ``Owned.is_owns, ``Owned.is_sub, ``Owned.part_own, ``Owned.part_heap] do
      thms ← thms.addConst f
    let mut sets := #[thms]
    for set in [`go_mem_norm_simp, `go_helpers] do
      if let some set ← getSimpExtension? set then sets := sets.push (← set.getTheorems)
    let procs ← Simp.getSimprocs
    let base := sets
    forallTelescopeReducing (← getConstInfo name).type fun args ty => do
      let α := (← whnfR ty).getAppArgs[0]!
      let α := if ty.isAppOfArity ``Owned 1 then ty.appArg! else α
      withLocalDeclD `x α fun x => do
      withLocalDeclD `R (← mkArrow (mkConst ``Loc) (mkSort .zero)) fun R => do
      withLocalDeclD `n (mkConst ``Nat) fun n => do
        let motive ← withLocalDeclD `q (← inferType (mkAppN d args)) fun q => do mkLambdaFVars #[q] (← mkAppM ``Owned.Is #[q, x, R, n])
        let opened ← mkCongrArg motive (mkAppN (mkConst unfold) args)
        let some (_, _, body) := (← inferType opened).eq? | return
        let body := body.headBeta
        let count ← IO.mkRef 0
        let rec go (e : Lean.Expr) (pf : Lean.Expr) (hs : Array Lean.Expr) (fuel : Nat) : TermElabM Unit := do
          let mut sets := base
          let mut t := sets[0]!
          for h in hs do t ← t.add (.fvar h.fvarId!) #[] h
          sets := sets.set! 0 t
          let congr := addSimpCongrTheoremEntry (← getSimpCongrTheorems) (← mkSimpCongrTheorem ``and_then 1000)
          let ctx ← Simp.mkContext { contextual := true } (simpTheorems := sets) (congrTheorems := congr)
          let (r, _) ← simp e ctx #[procs]
          let pf ← mkEqTrans pf (← r.getProof)
          match fuel, choice? r.expr with
          | fuel+1, some c =>
            withLocalDeclD `h c fun h => go r.expr pf (hs.push h) fuel
            withLocalDeclD `h (mkNot c) fun h => go r.expr pf (hs.push h) fuel
          | _, _ =>
            count.modify (· + 1)
            -- Split off the value, the locations and the size.
            let rec conj (e : Lean.Expr) : Array Lean.Expr := if e.isAppOfArity ``And 2 then conj (e.getArg! 0) ++ conj (e.getArg! 1) else #[e]
            let parts := conj r.expr
            let isEqOf (v e : Lean.Expr) := e.isAppOfArity ``Eq 3 && e.getArg! 1 == v
            let some V := parts.find? (isEqOf x) | throwError "{name}: no value in {r.expr}"
            let some W := parts.find? (isEqOf R) | throwError "{name}: no locations in {r.expr}"
            let some N := parts.find? (isEqOf n) | throwError "{name}: no size in {r.expr}"
            let S := parts.filter fun e => e != V && e != W && e != N
            let S := if S.isEmpty then mkConst ``True else S.pop.foldr mkAnd S.back!
            let xs := args ++ hs
            let found := mkAnd S (mkAnd V (mkAnd W N))
            let assoc ← do
              let m ← mkFreshExprMVar (← mkForallFVars #[x, R, n] (mkIff r.expr found))
              let (left, _) ← Lean.Elab.runTactic m.mvarId! (← `(tactic| (intros; simp only [and_assoc, true_and])))
              unless left.isEmpty do throwError "{name}: can't sort {r.expr}"
              instantiateMVars m
            let m ← mkLambdaFVars #[x, R, n] (← mkAppM ``Iff.trans #[← mkAppM ``iff_of_eq #[pf], mkApp3 assoc x R n])
            let whole ← mkAppM ``Owned.step #[m]
            let shown ← Meta.deltaExpand (← inferType whole) (· == ``Mem.Sep)
            let type ← instantiateMVars (← mkForallFVars xs (← Core.betaReduce shown))
            let value ← instantiateMVars (← mkLambdaFVars xs whole)
            let rule := name ++ Name.mkSimple s!"path{← count.get}"
            addDecl (.thmDecl { name := rule, levelParams := [], type, value })
        go body opened #[] 6

  -- framing
  let d := mkIdent (`_root_ ++ name)
  let base := `_root_ ++ name
  let info ← Lean.Elab.Command.liftCoreM (getConstInfo name)
  let n := info.type.getForallBinderNames.length - 1
  let xs := (Array.range n).map fun i => mkIdent (Name.mkSimple s!"a{i}")
  let rule (s : String) := mkIdent (base ++ Name.mkSimple s)
  let bs ← xs.mapM fun x => `(bracketedBinder| ($x : _))
  let is ← xs.mapM fun x => `(bracketedBinder| {$x : _})
  let p := mkIdent `p
  let r := mkIdent `r
  let holes ← xs.mapM fun _ => `(_)
  let run (c : TSyntax `command) := Lean.Elab.Command.elabCommand c
  -- Parts that another definition describes are framed by its own rule.
  let others ← (ownedExt.getState (← getEnv)).filter (· != name) |>.mapM fun other => do
    let info ← Lean.Elab.Command.liftCoreM (getConstInfo other)
    let hs ← (List.range (info.type.getForallBinderNames.length - 1)).toArray.mapM fun _ => `(_)
    let frame := mkIdent (`_root_ ++ other ++ `frame)
    `(tactic| refine Owned.kept_sub (fun x R n i => $frame h h' $hs* x R n i) fun _ => ?_)
  let steps ← `(tactic| repeat' first
    | exact Owned.kept_done
    | refine Owned.kept_if ?_ ?_
    | refine Owned.kept_ask fun _ => ?_
    | refine Owned.kept_owns ?_
    $[| $others:tactic]*
    | refine Owned.kept_sub (fun x R n i => $(mkIdent `ih) $holes* (x, R, n) i) fun _ => ?_)
  -- Lean states this rule on demand.
  let recursive ← try
      discard <| Lean.Elab.Command.liftCoreM (realizeGlobalConstNoOverload (mkIdent (`_root_ ++ name ++ `partial_correctness)))
      pure true
    catch _ => pure false
  if !recursive then
    run (← `(theorem $(rule "frame") (h h' : Loc → Val) $bs* : ∀ x R n, ($d h $xs*).Is x R n → (∀ l, R l → h' l = h l) → ($d h' $xs*).Is x R n := by
      unfold $d:ident
      refine Owned.kept_start (h := h) (h' := h') ?_
      $steps:tactic))
  else run (← `(theorem $(rule "frame") (h h' : Loc → Val) $bs* : ∀ x R n, ($d h $xs*).Is x R n → (∀ l, R l → h' l = h l) → ($d h' $xs*).Is x R n := by
      have key := $(mkIdent (name ++ `partial_correctness)) h (fun $(xs.push p)* => (∀ l, ($p).2.1 l → h' l = h l) → ($d h' $xs*).Is ($p).1 ($p).2.1 ($p).2.2) (by
        intro rec $(mkIdent `ih) $(xs.push r)* i
        rw [$d:ident]
        revert i
        refine Owned.kept_start (h := h) (h' := h') ?_ ($r).1 ($r).2.1 ($r).2.2
        $steps:tactic)
      exact fun x R n i => key $xs* (x, R, n) i))
  run (← `(theorem $(rule "write") {w : World} $is* {l : Loc} {v : Val} (o : ($d w.heap $xs*).ok) (out : ¬ ($d w.heap $xs*).region l) :
      $d (w.write l v).heap $xs* = $d w.heap $xs* := Owned.keep_write (q := fun h => $d h $xs*) (fun h h' => $(rule "frame") h h' $xs*) o out))
  run (← `(theorem $(rule "alloc") {w : World} $is* {init : Nat → Val} (v : w.valid) (o : ($d w.heap $xs*).ok) (held : ∀ l, ($d w.heap $xs*).region l → 0 < w.own l) :
      $d (w.alloc init).heap $xs* = $d w.heap $xs* := Owned.keep_alloc (q := fun h => $d h $xs*) (fun h h' => $(rule "frame") h h' $xs*) v o held))
  run (← `(theorem $(rule "moved") {r m : Loc → Prop} {w w' : World} $is* (fr : Frame r m w w') (v : w.valid) (o : ($d w.heap $xs*).ok) (held : ∀ l, ($d w.heap $xs*).region l → 0 < w.own l)
      (out : ∀ l, ($d w.heap $xs*).region l → ¬ r l) :
      $d w'.heap $xs* = $d w.heap $xs* := Owned.keep_frame (q := fun h => $d h $xs*) (fun h h' => $(rule "frame") h h' $xs*) fr v o held out))
  -- A call that only reads. The search doesn't discharge the last condition above.
  run (← `(theorem $(rule "same") {m : Loc → Prop} {w w' : World} $is* (fr : Frame (fun _ => False) m w w') (v : w.valid) (o : ($d w.heap $xs*).ok) (held : ∀ l, ($d w.heap $xs*).region l → 0 < w.own l) :
      $d w'.heap $xs* = $d w.heap $xs* := $(rule "moved") fr v o held fun _ _ => id))

-- `go_mem_unfold` replaces the folded definitions by their bodies.
macro "go_mem_unfold" : tactic =>
  `(tactic| simp only [go_mem_folded, go_mem_norm_simp, BitVec.reduceToInt, Int.reduceToNat, ↓reduceIte] at *)

-- One part of a program or contract. Without this, `simp` first simplifies
-- all of `program` to look up its `spec`, and all of a contract to look up its
-- permissions.
def openPart (e : Lean.Expr) : Simp.SimpM Simp.DStep := withDefault do
  let some f := e.getAppFn.constName? | return .continue
  let some info ← getProjectionFnInfo? f |
    let some e' ← unfoldDefinition? e | return .continue
    return .visit e'.headBeta
  unless e.getAppNumArgs > info.numParams do return .continue
  let whole ← whnf (e.getArg! info.numParams)
  let some c ← isConstructorApp? whole | return .continue
  let part := whole.getArg! (c.numParams + info.i)
  return .visit (mkAppN part (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs)).headBeta

dsimproc_decl openSpec (Program.spec _) := openPart
dsimproc_decl openKeeps (Contract.keeps _ _ _) := openPart
dsimproc_decl openTakes (Contract.takes _ _ _) := openPart
dsimproc_decl openGives (Contract.gives _ _ _ _ _) := openPart
dsimproc_decl openPre (Contract.pre _ _ _) := openPart
dsimproc_decl openPost (Contract.post _ _ _ _ _) := openPart
dsimproc_decl openNeeds (Contract.needs _ _ _) := openPart
dsimproc_decl openReturns (Contract.returns _ _ _ _ _) := openPart
dsimproc_decl openMoved (Contract.moved _ _ _ _) := openPart
dsimproc_decl openScopeNeeds (Scope.needs _) := openPart
dsimproc_decl openScopeMoved (Scope.moved _ _) := openPart
dsimproc_decl openScopeKeeps (Scope.keeps _ _) := openPart
dsimproc_decl openScopeTakes (Scope.takes _) := openPart
dsimproc_decl openScopeStart (Scope.start _) := openPart
dsimproc_decl openScopePart (Scope.part _) := openPart
dsimproc_decl openScope (Contract.scope _ _ _ _) := openPart

-- The simplification of the expression layer: evaluate `safe`, `eval`
-- and `claim` and unfold the program and callee contracts. No arithmetic
-- and no search.
def normTactic (prog : Term) (locs : Array Ident) : TacticM (TSyntax `tactic) := do
  if locs.isEmpty then
    `(tactic| simp only [$prog:term, ↓openSpec, ↓openKeeps, ↓openTakes, ↓openGives, ↓openPre, ↓openPost, ↓openNeeds,
      ↓openReturns, ↓openMoved, ↓openScopeNeeds, ↓openScopeMoved, ↓openScopeKeeps, ↓openScopeTakes, ↓openScopeStart,
      ↓openScopePart, ↓openScope,
      go_helpers, go_mem_norm_simp, BitVec.reduceToInt, Int.reduceToNat, ↓reduceIte])
  else
    let hs : Array Term := locs.map fun i => ⟨i.raw⟩
    `(tactic| simp only [$prog:term, ↓openSpec, ↓openKeeps, ↓openTakes, ↓openGives, ↓openPre, ↓openPost, ↓openNeeds,
      ↓openReturns, ↓openMoved, ↓openScopeNeeds, ↓openScopeMoved, ↓openScopeKeeps, ↓openScopeTakes, ↓openScopeStart,
      ↓openScopePart, ↓openScope,
      go_helpers, go_mem_norm_simp, GV.DictOf.eq_iff, GV.Mem.Dict.get_value, BitVec.reduceToInt, Int.reduceToNat, ↓reduceIte] at $hs*)

-- Simplify where shares may have moved, the argument `d` of a goal
-- `vc o x c d w s q`. Each call adds to it, and every later condition reads it.
def normMoved (prog : Term) (g : MVarId) : TacticM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless t.isAppOfArity ``vc 9 do return g
  let args := t.getAppArgs
  let saved ← getGoals
  setGoals [g]
  let { ctx, simprocs, .. } ← mkSimpContext (← normTactic prog #[]) (eraseLocal := false)
  setGoals saved
  let (r, _) ← Meta.simp args[5]! ctx simprocs
  let some proof := r.proof? | return ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 5 r.expr))
  let f ← withLocalDeclD `d (← inferType args[5]!) fun d => mkLambdaFVars #[d] (mkAppN t.getAppFn (args.set! 5 d))
  g.replaceTargetEq (mkAppN t.getAppFn (args.set! 5 r.expr)) (← mkCongrArg f proof)

-- The bounds that a rule about a slice asks for. A slice of a fresh or a
-- resliced slice asks for the capacity of that one.
elab "go_mem_slice_side" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if (t.find? fun e => e.isConstOf ``freshSlice || e.isConstOf ``subslice || e.isConstOf ``Slice.extend).isSome then
    evalTactic (← `(tactic| try simp (disch := omega) only [GV.Mem.freshSlice_capacity, GV.Mem.subslice_capacity,
      GV.Mem.freshSlice_size, GV.Mem.subslice_size, GV.Mem.Slice.extend_capacity,
      Int.toNat_natCast, Int.toNat_zero, Nat.sub_zero, Int.reduceToNat]))
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| omega))

attribute [go_mem_lengths_simp]
  GV.signed_word GV.signed_ofInt GV.Automation.signedWordAdd GV.Automation.signedLitAddWord GV.Automation.signedWordSub GV.Automation.wordMulLit GV.Automation.wordLitMul GV.Automation.natTmod GV.Automation.natTmodLit GV.Automation.addLitAdd GV.Automation.iteToInt GV.Automation.iteAdd GV.Automation.iteSub GV.Automation.wordDivLit GV.Automation.wordRemLit Int.toNat_sub Int.toNat_natCast Int.natCast_nonneg GV.Automation.wordInj GV.Automation.wordLit
  GV.Automation.wordAddLit Int.bmod_eq_of_le Int.toNat_zero GV.Automation.wordEqZero Nat.le_refl
  Nat.zero_le GV.Mem.freshSlice_size GV.Mem.freshSlice_capacity GV.Mem.freshSlice_nil
  GV.Mem.freshSlice_id GV.Mem.freshSlice_offset GV.Mem.Slice.extend_size
  GV.Mem.Slice.extend_capacity GV.Mem.Slice.extend_nil GV.Mem.Slice.extend_id
  GV.Mem.Slice.extend_offset GV.Mem.subslice_at GV.Mem.subslice_size GV.Mem.subslice_capacity
  GV.Mem.subslice_id GV.Mem.subslice_nil GV.Mem.subslice_region GV.Mem.freshSlice_region
  GV.Mem.Slice.extend_region GV.Mem.freshSlice_at GV.Mem.Slice.extend_at GV.Mem.Slice.getD_contents GV.Mem.getD_view GV.Mem.subslice_fresh GV.Mem.subslice_subslice GV.Mem.World.hold_own GV.Mem.World.hold_heap GV.Mem.byteString_safe GV.Mem.byteString_length GV.Mem.byteString_getD GV.low_natural false_and and_false exists_false not_false_eq_true GV.getD_take Nat.min_eq_left Nat.min_eq_right
  GV.Mem.Sep.none_left GV.Mem.Sep.none_right
  Nat.sub_zero Nat.mul_div_cancel Nat.mul_div_cancel_left Nat.zero_add not_true_eq_false Nat.not_lt_zero Nat.lt_irrefl
  not_false_eq_true false_implies implies_true forall_const true_or or_true true_and and_true

-- Words of naturals as naturals: `(word n).toInt` is `n` and a length
-- compared with a word literal is a natural equation. The discharger uses
-- the bounds in scope, such as the slice bounds `noteFits` adds.
def wordTactic (locs : Array Ident) : TacticM (TSyntax `tactic) := do
  if locs.isEmpty then
    `(tactic| simp (config := { contextual := true }) (disch := go_mem_slice_side) only [go_mem_lengths_simp,
      Int.reduceToNat, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub])
  else
    let hs : Array Term := locs.map fun i => ⟨i.raw⟩
    `(tactic| simp (config := { contextual := true }) (disch := go_mem_slice_side) only [go_mem_lengths_simp,
      Int.reduceToNat, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub] at $hs*)

-- State the bounds `Slice.fits` of each slice whose length appears in `es`,
-- once per slice, as `xs_fits` for a variable `xs`.
def noteFits (g : MVarId) (es : Array Lean.Expr) : MetaM MVarId := g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  for e in es do
    (← instantiateMVars e).forEach fun t => do
      if (t.isAppOfArity ``Slice.size 2 || t.isAppOfArity ``Slice.capacity 2) && !t.hasLooseBVars then
        slices.modify (·.insert t.appArg!)
  let mut g := g
  for s in ← slices.get do
    let proof ← mkAppM ``Slice.fits #[s]
    let fact ← inferType proof
    let known ← g.withContext do return (← getLCtx).any fun h => h.type == fact
    unless known do
      let name ← g.withContext do
        if let .fvar id := s then
          return Name.mkSimple s!"{(← id.getUserName).eraseMacroScopes}_fits"
        return `fits
      g := (← g.note name proof).2
  return g

-- `s.size = n` for a numeral or a variable `n`: a length to substitute.
def isSizeRule (ty : Lean.Expr) : Bool :=
  ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``Slice.size 2 &&
    ((ty.getArg! 2).nat?.isSome || (ty.getArg! 2).isFVar)

-- Normalize the given hypotheses of a goal once, as they are introduced.
-- Later goals inherit them in this form.
def normHyps (prog : Term) (g : MVarId) (names : Array String) : TacticM (Option MVarId) := do
  let saved ← getGoals
  setGoals [g]
  try
    let locs := names.map (mkIdent ∘ Name.mkSimple)
    evalTactic (← `(tactic| try $(← normTactic prog locs):tactic))
    let some g ← pure (← getGoals).head? | return none
    -- Lengths and positions as naturals, with the bounds of each slice.
    let types ← g.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun d =>
        if names.contains d.userName.toString then some d.type else none
    let g ← noteFits g types.toArray
    setGoals [g]
    evalTactic (← `(tactic| try $(← wordTactic locs):tactic))
    let some g ← pure (← getGoals).head? | return none
    -- A length fixed to a numeral or a variable replaces the length in the
    -- new facts.
    let (rules, others) ← g.withContext do
      let mut rules := #[]
      let mut others := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if isSizeRule ty then rules := rules.push (mkIdent d.userName)
        else if names.contains d.userName.toString then others := others.push (mkIdent d.userName)
      return (rules, others)
    let g ← if rules.isEmpty || others.isEmpty then pure g else do
      setGoals [g]
      let rs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← rules.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
      let hs : Array Term := others.map fun i => ⟨i.raw⟩
      evalTactic (← `(tactic| try simp only [$rs,*, Nat.reduceAdd, Nat.reduceSub] at $hs*))
      let some g ← pure (← getGoals).head? | return none
      pure g
    -- A hypothesis that became `True` says nothing.
    g.withContext do
      let mut g := g
      for d in ← getLCtx do
        if names.contains d.userName.toString && (← instantiateMVars d.type).isConstOf ``True then
          g ← g.clear d.fvarId
      return some g
  finally
    setGoals saved

-- A value worth substituting: a variable, a literal or a constructor of
-- such values.
partial def cheap (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  e.isFVar || e.isConst || e.isLit || (e.nat?.isSome) ||
    (e.getAppFn.isConst && e.getAppArgs.all fun a => a.isSort || cheap a || !a.hasFVar)

-- A readable identifier part: `items.local4` → `items`, `$r` → `r`.
def ident (s : String) : String :=
  let base := (s.splitOn ".local").headD s
  let base := if base.startsWith "$" then base.drop 1 else base
  let base := base.map fun c => if c.isAlphanum || c == '_' then c else '_'
  if base.isEmpty then "x" else base

-- The next occurrence of a kind: `Push1`, `Push2`, `loop1`, ...
def next (kind : String) : VcM String := do
  let n := ((← get).getD kind 0) + 1
  modify (·.insert kind n)
  return s!"{kind}{n}"

-- A source name, numbered from its second use: `x`, then `x_2`.
def unique (base : String) : VcM String := do
  let n := ((← get).getD s!"name:{base}" 0) + 1
  modify (·.insert s!"name:{base}" n)
  return if n == 1 then base else s!"{base}_{n}"

-- A name that the goal doesn't use yet: `i`, then `i_2`.
def freeName (g : MVarId) (base : String) : MetaM String := g.withContext do
  let ctx ← getLCtx
  let used (n : String) := (ctx.findFromUserName? (Name.mkSimple n)).isSome
  if !used base then return base
  let mut i := 2
  while used s!"{base}_{i}" do i := i + 1
  return s!"{base}_{i}"

def tag (g : MVarId) (base part : String) : MetaM Unit :=
  g.setTag (Name.mkStr (Name.mkSimple base) part)

-- Put the goals of one branch under `pre`, as in `if1_then.ensures1`.
def under (pre : String) (gs : List MVarId) : MetaM (List MVarId) := do
  for g in gs do
    g.setTag (Name.mkSimple pre ++ (← g.getTag))
  return gs

-- Close `Meets o id c` with the interpretation fact for callee `id`.
def closeMeets (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (← instantiateMVars d.type).isAppOf ``Meets then
        if ← withReducible (isDefEq d.type t) then
          g.assign d.toExpr
          return

def andSplit (g : MVarId) : MetaM (MVarId × MVarId) := do
  match ← g.apply (mkConst ``And.intro) with
  | [l, r] => return (l, r)
  | _ => throwError "go_mem_vcs: expected a conjunction{indentExpr (← g.getType)}"

def introNamed (g : MVarId) (n : String) : MetaM (FVarId × MVarId) :=
  g.intro (Name.mkSimple n)

-- Unfold definitions at the head until `both` appears, as contract
-- conditions are conjunctions of clauses.
def reveal (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.headBeta
  if e.isAppOfArity ``GV.both 2 then return some e
  whnfUntil e ``GV.both

-- Two clauses `p` and `q` of a condition `c`, with a proof of
-- `claim c ↔ claim p ∧ claim q`. A call of a definition binds its arguments
-- first, so its clauses count as clauses of the condition.
partial def halves (c : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  if let some b ← reveal c then
    let (p, q) := (b.getArg! 0, b.getArg! 1)
    return some (p, q, ← mkAppM ``GV.claim_both #[p, q])
  let some c ← whnfUntil c ``Expr.bind | return none
  unless c.isAppOfArity ``Expr.bind 4 do return none
  let (e, f) := (← whnfR (c.getArg! 2), c.getArg! 3)
  if e.isAppOfArity ``Expr.pure 2 then
    let x := e.getArg! 1
    let some (p, q, h) ← halves (mkApp f x).headBeta | return none
    return some (p, q, ← mkAppM ``Iff.trans #[← mkAppM ``claimBindPure #[x, f], h])
  let α := c.getArg! 0
  withLocalDeclD `x α fun x => do
    let some (p, q, h) ← halves (mkApp f x).headBeta | return none
    let (p, q) := (← mkLambdaFVars #[x] p, ← mkLambdaFVars #[x] q)
    let iff ← mkAppOptM ``claimBindBoth
      #[none, some e, some f, some p, some q, some (← mkLambdaFVars #[x] h)]
    return some (← mkAppM ``Expr.bind #[e, p], ← mkAppM ``Expr.bind #[e, q], iff)

-- Split `claim c` into one goal per clause.
partial def splitClaim (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  unless t.isAppOfArity ``GV.claim 1 do return [g]
  match ← halves (t.getArg! 0) with
  | some (_, _, iff) =>
    let [g'] ← g.apply (← mkAppM ``Iff.mpr #[iff]) | throwError "go_mem_vcs: claim"
    let (l, r) ← andSplit g'
    return (← splitClaim l) ++ (← splitClaim r)
  | none => return [g]

-- Tag the clauses of a goal: `base` alone for one clause, else `base1`, ...
def tagClauses (gs : List MVarId) (base : Name) (pfx : String) : MetaM Unit := do
  for (g, i) in gs.zipIdx do
    let part := if gs.length == 1 then pfx else s!"{pfx}{i + 1}"
    g.setTag (if base.isAnonymous then Name.mkSimple part else Name.mkStr base part)

-- Split a hypothesis `claim c` into one hypothesis per clause, named
-- `base_ens1`, ...
partial def splitClaimHyp (g : MVarId) (h : FVarId) (base : String) (pfx := "ens") : MetaM MVarId := g.withContext do
  let rec parts (p : Lean.Expr) : MetaM (Array Lean.Expr) := do
    let t := (← instantiateMVars (← inferType p)).headBeta
    unless t.isAppOfArity ``GV.claim 1 do return #[p]
    match ← halves (t.getArg! 0) with
    | some (_, _, iff) =>
      let both ← mkAppM ``Iff.mp #[iff, p]
      return (← parts (← mkAppM ``And.left #[both])) ++ (← parts (← mkAppM ``And.right #[both]))
    | none => return #[p]
  let ps ← parts (.fvar h)
  if ps.size ≤ 1 then return g
  let mut g := g
  let mut i := 0
  for p in ps do
    i := i + 1
    g := (← g.note (Name.mkSimple s!"{base}_{pfx}{i}") p).2
  g.clear h

-- The binder name of a continuation, if it is a lambda.
def binderOf (k : Lean.Expr) (fallback : String) : String :=
  match k.consumeMData with
  | .lam n .. =>
    match n.eraseMacroScopes.components.head? with
    | some c => ident (c.toString (escape := false))
    | none => fallback
  | _ => fallback

-- Unfold a command until a constructor of `Cmd` or a `dite` appears.
partial def revealCmd (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnfCore e
  if e.isAppOfArity ``dite 5 then return e
  if let some n := e.getAppFn.constName? then
    if (← getEnv).find? n |>.any (·.isCtor) then return e
  match ← unfoldDefinition? e with
  | some e' => revealCmd e'
  | none => whnf e

def reduceMatcher? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  match ← Meta.reduceMatcher? e with
  | .reduced e => return some e
  | _ => return none

-- Select fields of a structure that is written out, as in `{ s with x := 1 }.y`.
partial def field (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  if let .proj _ i s := e then
    let s ← field s
    if let some c ← isConstructorApp? s then
      return ← field (s.getArg! (c.numParams + i))
    return e
  let some f := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? f | return e
  unless e.getAppNumArgs == info.numParams + 1 do return e
  let s ← field e.appArg!
  if let some c ← isConstructorApp? s then
    return ← field (s.getArg! (c.numParams + info.i))
  return e

-- Introduce a value `v` and its definition `e = v`. A cheap value replaces
-- the variable. A new slice keeps only what is known about it.
def bindValue (prog : Term) (g : MVarId) (name : String) (safe := false) : TacticM (Option MVarId) := do
  let (x, g) ← introNamed g name
  let (d, g) ← introNamed g s!"{name}_def"
  -- Look the variables up in a step of its own, before any arithmetic. The
  -- kernel computes with large numbers only in terms without free variables.
  let (d, g) ← g.withContext do
    let ty ← instantiateMVars (← d.getType)
    let ty' ← Meta.transform (← Core.betaReduce ty) (pre := fun e => do
      let e' ← field e
      return if e' == e then .continue else .visit e')
    if ty' == ty then return (d, g)
    let (d', g) ← g.note (Name.mkSimple s!"{name}_def") (← mkExpectedTypeHint (.fvar d) ty') ty'
    return (d', ← g.clear d)
  let (ok, g) ← if safe then do let (ok, g) ← introNamed g "ok"; pure (some ok, g) else pure (none, g)
  let ty ← g.withContext do instantiateMVars (← d.getType)
  if (← g.withContext do whnfR (← x.getType)).isConstOf ``Unit then
    let g ← match ok with | some ok => g.clear ok | none => pure g
    return some (← (← g.clear d).tryClear x)
  if let some ok := ok then
    if ((ty.eq?.map (·.2.1)).any fun l => l.isAppOfArity ``GV.eval 2 && (l.getArg! 1).getAppFn.isConstOf ``freshSlice) then
      let facts ← g.withContext do mkAppM ``freshSlice_facts #[mkFVar d, mkFVar ok]
      let (h, g) ← g.note `facts facts
      let some (g : MVarId) ← (do
        let mut g := g
        let mut p := mkFVar h
        for part in ["id", "offset", "size", "capacity"] do
          g := (← g.note (Name.mkSimple s!"{name}_{part}") (← g.withContext do mkAppM ``And.left #[p])).2
          p ← g.withContext do mkAppM ``And.right #[p]
        g := (← g.note (Name.mkSimple s!"{name}_nil") p).2
        pure (some (← (← (← g.clear h).clear ok).clear d)) : MetaM (Option MVarId)) | return none
      return ← normHyps prog g (#["id", "offset", "size", "capacity", "nil"].map fun p => s!"{name}_{p}")
  let g ← match ok with | some ok => g.clear ok | none => pure g
  let some g ← normHyps prog g #[s!"{name}_def"] | return none
  g.withContext do
    let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"{name}_def") | return some g
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isFVar && cheap (t.getArg! 1) then
      return some (← substCore g d.fvarId (symm := true)).2
    return some g

-- The Go variables as a structure that is written out field by field.
def fieldsOf (s : Lean.Expr) : MetaM Lean.Expr := do
  let s ← whnfCore s
  let s ← if (← isConstructorApp? s).isSome then pure s else whnf s
  let some c ← isConstructorApp? s | return s
  let args ← s.getAppArgs.mapIdxM fun i a => if i < c.numParams then pure a else field a
  return mkAppN s.getAppFn args

-- Split a goal `Inv i m` into the invariant's clauses, the safety of the
-- measure and its lower bound.
def splitInv (g : MVarId) (name : String) (pfx : String) : MetaM (List MVarId) := do
  let t ← whnfR (← instantiateMVars (← g.getType)).headBeta
  unless t.isAppOf ``Inv do return [g]
  let g ← g.replaceTargetDefEq (← unfoldDefinition t)
  let (c, rest) ← andSplit g
  let (m, b) ← andSplit rest
  let cs ← splitClaim c
  tagClauses cs (Name.mkSimple name) pfx
  tag m name "measure"; tag b name "bound"
  return cs ++ [m, b]

-- Split a hypothesis `Inv i m` into `base1`, ..., `base_measure` and `base_bound`.
def splitInvHyp (g : MVarId) (h : FVarId) (base : String) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  unless t.headBeta.isAppOf ``Inv do return g
  let g ← g.replaceLocalDeclDefEq h (← unfoldDefinition t.headBeta)
  g.withContext do
  let p := Lean.Expr.fvar h
  let claim ← mkAppM ``And.left #[p]
  let rest ← mkAppM ``And.right #[p]
  let (_, g) ← g.note (Name.mkSimple base) claim
  let (_, g) ← g.note (Name.mkSimple s!"{base}_measure") (← mkAppM ``And.left #[rest])
  let (_, g) ← g.note (Name.mkSimple s!"{base}_bound") (← mkAppM ``And.right #[rest])
  let g ← g.clear h
  g.withContext do
    let some d := (← getLCtx).findFromUserName? (Name.mkSimple base) | return g
    let g' ← splitClaimHyp g d.fvarId base
    -- Name the clauses `base1`, `base2`, ... as invariants read.
    g'.withContext do
      let mut g'' := g'
      for d in (← getLCtx) do
        let n := d.userName.toString
        if n.startsWith s!"{base}_ens" then
          g'' ← g''.rename d.fvarId (Name.mkSimple s!"{base}{n.drop (base.length + 4)}")
      return g''

-- Name the goals of a permission: `base_apart`, `base_full`, `base_share`.
-- A trivial one disappears later.
def tagAccess (base : Name) (pfx : String) (gs : List (MVarId × String)) : MetaM Unit := do
  for (g, part) in gs do
    let n := s!"{pfx}{part}"
    g.setTag (if base.isAnonymous then Name.mkSimple n else Name.mkStr base n)

-- Apply a lemma to a goal and return the goals for the named premises. The
-- caller can choose one argument.
def step (g : MVarId) (lemma : Name) (names : List Name) (choice : Option (Name × Lean.Expr) := none) :
    MetaM (List MVarId) := g.withContext do
  let c ← mkConstWithFreshMVarLevels lemma
  let (args, bis, ty) ← forallMetaTelescope (← inferType c)
  if let some (n, e) := choice then
    for a in args do
      if (← a.mvarId!.getDecl).userName == n then unless ← isDefEq a e do throwError "go_mem_vcs: {n}"
  unless ← isDefEq (← g.getType) ty do
    throwError "go_mem_vcs: {lemma} does not fit{indentExpr (← g.getType)}"
  g.assign (mkAppN c args)
  let mut found := []
  for (a, i) in args.zipIdx do
    if bis[i]!.isInstImplicit && !(← a.mvarId!.isAssigned) then
      a.mvarId!.assign (← synthInstance (← a.mvarId!.getType))
  for n in names do
    let some a ← args.reverse.findM? fun a => return (← a.mvarId!.getDecl).userName == n
      | throwError "go_mem_vcs: {lemma} has no premise {n}"
    let g' := a.mvarId!
    let t := (← instantiateMVars (← g'.getType)).headBeta
    found := found ++ [← g'.replaceTargetDefEq t]
  return found

-- `c.keeps w a` with the contract written out.
def openContract (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  unless e.isAppOf ``Contract.keeps && e.getAppNumArgs == 5 do return e
  let args := e.getAppArgs
  let c ← whnf args[2]!
  whnfCore (← field (mkAppN e.getAppFn (args.set! 2 c)))

-- The permissions to have at a loop and at the end. Borrows that name the
-- same locations as on entry are still there unless a call took some, so
-- only the rest needs a proof.
def splitHas (prog : Term) (g : MVarId) (base : Name) (pfx : String) : TacticM (List MVarId) := g.withContext do
  let saved ← saveState
  try
    let [still, same] ← step g ``Scope.has_none [`still, `same] | throwError "has"
    same.withContext do
      let t ← instantiateMVars (← same.getType)
      let some (_, l, r) := t.eq? | throwError "has"
      let l ← openContract l
      let r ← openContract r
      unless ← withReducible (isDefEq l r) do throwError "has"
      same.assign (← mkEqRefl l)
    let some start := (← getLCtx).findFromUserName? `start | throwError "has"
    -- The premise `start` is the only one left.
    let gs ← getMVars (← instantiateMVars (mkMVar g))
    for m in gs do
      if m != still then
        unless ← isDefEq (mkMVar m) start.toExpr do throwError "has"
    tagAccess base pfx [(still, "kept")]
    return [still]
  catch _ => saved.restore
  let gs ← step g ``Scope.has_parts [`apart, `writes, `reads]
  let gs ← gs.filterMapM fun g => do
    let (_, g) ← introNamed g "frame"
    let (_, g) ← introNamed g "valid_end"
    normHyps prog g #["frame"]
  let [a, f, s] := gs | return gs
  tagAccess base pfx [(a, "apart"), (f, "full"), (s, "share")]
  return gs

-- The fields that a command never changes, by position. Every assignment
-- `{ s with x := e }` elaborates to a constructor with the other fields of
-- `s`, so look at all of them.
def kept (ctor : Name) (params fields : Nat) (c : Lean.Expr) : MetaM (Array Bool) := do
  let out ← IO.mkRef (Array.replicate fields true)
  c.forEach fun e => do
    unless e.isAppOfArity ctor (params + fields) do return
    for i in [0:fields] do
      let a := e.getArg! (params + i)
      let same ← match a with
        | .proj _ j (.bvar _) => pure (i == j)
        | _ =>
          if let some f := a.getAppFn.constName? then
            if let some info ← getProjectionFnInfo? f then
              pure (info.ctorName == ctor && info.i == i && a.appArg!.isBVar)
            else pure false
          else pure false
      unless same do out.modify (·.set! i false)
  out.get

-- `fun _ s => s.x = v ∧ ...` for the fields that a loop keeps.
def keepOf (s : Lean.Expr) (same : Array Bool) : MetaM Lean.Expr := do
  let σ ← inferType s
  let some c ← isConstructorApp? s | throwError "go_mem_vcs: the variables of a loop are not known"
  withLocalDeclD `w (mkConst ``World) fun w => withLocalDeclD `s σ fun x => do
    let mut p := mkConst ``True
    for i in (List.range c.numFields).reverse do
      if same[i]! then
        let e ← mkEq (← mkProjection x (getStructureFields (← getEnv) c.induct)[i]!) (s.getArg! (c.numParams + i))
        p := mkAnd e p
    mkLambdaFVars #[w, x] p

-- Prove `keep w s`: every kept field is the same term.
partial def closeKeep (g : MVarId) : MetaM Unit := g.withContext do
  let t ← whnfCore (← instantiateMVars (← g.getType)).headBeta
  if t.isAppOfArity ``And 2 then
    let g ← g.replaceTargetDefEq t
    let (l, r) ← andSplit g
    l.refl
    closeKeep r
  else g.assign (mkConst ``True.intro)

-- Introduce the variables at the start of an iteration by their Go names,
-- and use the values that the loop keeps.
partial def introState (g : MVarId) : VcM MVarId := do
  let (s, g) ← introNamed g "state"
  let (keep, g) ← introNamed g "keep"
  let names ← g.withContext do
    let .const S _ := (← whnfR (← inferType (.fvar s))).getAppFn | return #[]
    return getStructureFields (← getEnv) S
  let (keep, g) ← do
    let (vs, g) ← g.revert #[keep]
    let #[sub] ← g.cases s | throwError "go_mem_vcs: the variables of a loop"
    let mut g := sub.mvarId
    for (f, n) in sub.fields.zip names do
      g ← g.rename f.fvarId! (Name.mkSimple (← freeName g (ident (n.toString (escape := false)))))
    let _ := vs
    g.intro `keep
  useKeep g (.fvar keep)
where
  useKeep (g : MVarId) (p : Lean.Expr) : MetaM MVarId := g.withContext do
    let t ← whnfCore (← instantiateMVars (← inferType p))
    unless t.isAppOfArity ``And 2 do return ← if p.isFVar then g.tryClear p.fvarId! else pure g
    let some (_, l, r) := (t.getArg! 0).eq? | throwError "go_mem_vcs: keep"
    let l ← field l
    let h ← mkAppM ``And.left #[p]
    let rest ← mkAppM ``And.right #[p]
    let restType ← inferType rest
    let (rest, g) ← g.note `keep rest restType
    let (e, g) ← g.note `keep_eq h (← mkEq l r)
    let g ← if p.isFVar then g.tryClear p.fvarId! else pure g
    -- Replace the new variable by the value before the loop.
    let (sub, g) ← substCore g e (symm := false) (tryToSkip := false)
    useKeep g ((sub.get rest).consumeMData)

-- Normalise the goals after a command until a known form appears.
partial def settle (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  if let some r ← reduceMatcher? t then
    return ← settle (← g.replaceTargetDefEq r.headBeta)
  g.replaceTargetDefEq t

-- Whether the borrows of a contract depend on what memory holds.
def keepsMove (contract : Lean.Expr) : MetaM Bool := do
  let some c ← isConstructorApp? (← whnf contract) | return true
  let .lam _ _ body _ := (c.numParams |> (← whnf contract).getArg!) | return true
  return body.hasLooseBVar 0

-- The Go name of an assigned variable or of a value bound for later use.
def bound (k : Lean.Expr) (fallback : String) : MetaM String := lambdaTelescope k fun xs _ => do
  let some x := xs.back? | return fallback
  match (← x.fvarId!.getUserName).eraseMacroScopes.components.head? with
    | some n => return ident (n.toString (escape := false))
    | none => return fallback

-- Only a single local assignment on each path can be joined. Unification
-- checks that the two setters are the same. For an empty arm, reflexivity
-- must recover the previous field and prove the whole state unchanged.
def joinBranch (prog : Term) (g : MVarId) (c : Lean.Expr) (name : String) :
    TacticM (Option (List MVarId × Option MVarId)) := do
  unless goverify.joinBranches.get (← getOptions) do return none
  let a := (c.getArg! 3).consumeMData.headBeta
  let b := (c.getArg! 4).consumeMData.headBeta
  let saved ← saveState
  let (cond, arms, k, setter) ← try
    if a.isAppOf ``Cmd.set && b.isAppOf ``Cmd.set then
      let [cond, yes, no, k] ← step g ``vc_join [`cond, `yes, `no, `next] | failure
      pure (cond, [("then", yes), ("else", no)], k, a)
    else if a.isAppOf ``Cmd.set && b.isAppOf ``Cmd.skip then
      let [kept, cond, yes, k] ← step g ``vc_join_then [`kept, `cond, `yes, `next] | failure
      kept.refl
      pure (cond, [("then", yes)], k, a)
    else if a.isAppOf ``Cmd.skip && b.isAppOf ``Cmd.set then
      let [kept, cond, no, k] ← step g ``vc_join_else [`kept, `cond, `no, `next] | failure
      kept.refl
      pure (cond, [("else", no)], k, b)
    else return none
  catch _ =>
    saved.restore
    return none
  tag cond name "cond"
  let mut checks := [cond]
  for (side, arm) in arms do
    let (_, arm) ← introNamed arm name
    if let some arm ← normHyps prog arm #[name] then
      tag arm s!"{name}_{side}" "safe"
      checks := checks ++ [arm]
  let value ← freeName k (← bound (setter.getArg! 4) "value")
  return some (checks, ← bindValue prog k value)

mutual

-- Walk a goal `vc o x c d w s q`.
partial def walk (prog : Term) (helpers : Array String) (loop : List String) (g : MVarId) :
    VcM (List MVarId) := do
  let g ← settle g
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``vc 9 do return ← finish prog helpers loop g t
  let args := t.getAppArgs
  let mut c := args[4]!.consumeMData.headBeta
  unless c.isAppOf ``Cmd.set do c ← revealCmd c
  let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 c |>.set! 7 (← fieldsOf args[7]!)))
  if c.isAppOfArity ``dite 5 then
    -- `append` branches on whether the backing has room.
    let name ← next "append"
    let cond := c.getArg! 1
    let (yes, no) ← g.byCases cond (Name.mkSimple s!"{name}_room")
    let h := mkIdent (Name.mkSimple s!"{name}_room")
    let rw (g : MVarId) (tac : TSyntax `tactic) : TacticM MVarId := do
      let saved ← getGoals
      setGoals [g]
      try
        evalTactic tac
        return (← getMainGoal)
      finally
        setGoals saved
    let yes ← rw yes.mvarId (← `(tactic| rw [dif_pos $h:ident]))
    let no ← rw no.mvarId (← `(tactic| rw [dif_neg $h:ident]))
    -- A branch whose condition contradicts known lengths closes here.
    let branch (g : MVarId) (tag : String) : VcM (List MVarId) := do
      let some g ← normHyps prog g #[s!"{name}_room"] | return []
      under tag (← walk prog helpers loop g)
    return (← branch yes s!"{name}_room") ++ (← branch no s!"{name}_grow")
  let some ctor := c.getAppFn.constName? | do tag g "vc" "open"; return [g]
  match ctor with
  | ``Cmd.reject =>
    let g ← g.replaceTargetDefEq (mkConst ``False)
    g.setTag `unreachable
    return [g]
  | ``Cmd.skip =>
    let [k] ← step g ``vc_skip [`next] | return []
    walk prog helpers loop k
  | ``Cmd.seq =>
    let [k] ← step g ``vc_seq [`first] | return []
    walk prog helpers loop k
  | ``Cmd.alloc =>
    let [k] ← step g ``vc_alloc [`next] | return []
    walk prog helpers loop k
  | ``Cmd.assign =>
    let [s, k] ← step g ``vc_assign [`safe, `next] | return []
    tag s (← next "assign") "safe"
    return s :: (← walk prog helpers loop k)
  | ``Cmd.set =>
    let name ← unique (← bound (c.getArg! 4) "value")
    let [s, k] ← step g ``vc_set [`safe, `next] | return []
    tag s name "safe"
    let some k ← bindValue prog k (← freeName k (← bound (c.getArg! 4) "value")) | return [s]
    return s :: (← walk prog helpers loop k)
  | ``Cmd.bind =>
    let name ← unique (← bound (c.getArg! 4) "value")
    let [s, k] ← step g ``vc_bind [`safe, `next] | return []
    tag s name "safe"
    let some k ← bindValue prog k (← freeName k (← bound (c.getArg! 4) "value")) (safe := true) | return [s]
    return s :: (← walk prog helpers loop k)
  | ``Cmd.branch =>
    let name ← next "if"
    if let some (checks, k) ← joinBranch prog g c name then
      let some k := k | return checks
      return checks ++ (← walk prog helpers loop k)
    let [s, yes, no] ← step g ``vc_branch [`cond, `yes, `no] | return []
    tag s name "cond"
    let (_, yes) ← introNamed yes name
    let (_, no) ← introNamed no name
    let ys ← match ← normHyps prog yes #[name] with | some g => walk prog helpers loop g | none => pure []
    let ns ← match ← normHyps prog no #[name] with | some g => walk prog helpers loop g | none => pure []
    return s :: (← under s!"{name}_then" ys) ++ (← under s!"{name}_else" ns)
  | ``Cmd.store =>
    let name ← next "store"
    let [l, v, f, k] ← step g ``vc_store [`loc, `value, `share, `next] | return []
    tag l name "loc"; tag v name "value"; tag f name "share"
    let (_, k) ← introNamed k s!"{name}_world"
    let (_, k) ← introNamed k s!"{name}_world_def"
    let some k ← normHyps prog k #[s!"{name}_world_def"] | return [l, v, f]
    return [l, v, f] ++ (← walk prog helpers loop k)
  | ``Cmd.call =>
    -- Cmd.call {σ R A B} id spec args k
    let id ← whnf (c.getArg! 4)
    let callee := match id.rawNatLit? <|> id.nat? with
      | some n => (helpers[n]?.map fun h => ident ((h.splitOn "/").getLast!)).getD "call"
      | none => "call"
    let name ← next callee
    let rule := if ← keepsMove (c.getArg! 5) then ``vc_call_moving else ``vc_call
    let [a, m, ap, wr, rd, p, k] ← step g rule [`args, `meets, `apart, `writes, `reads, `pre, `next]
      | return []
    closeMeets m
    tag a name "args"; tag m name "meets"; tag ap name "apart"; tag wr name "writes"; tag rd name "reads"
    let (_, p) ← introNamed p "lent"
    let (_, p) ← introNamed p "lent_pos"
    let some p ← normHyps prog p #["lent_pos"] | return [a, m, ap, wr, rd]
    let pres ← splitClaim p
    tagClauses pres (Name.mkSimple name) "pre"
    let (_, k) ← introNamed k name
    let (_, k) ← introNamed k s!"{name}_world"
    let (_, k) ← introNamed k s!"{name}_lent"
    let (_, k) ← introNamed k s!"{name}_back"
    let (hp, k) ← introNamed k s!"{name}_post"
    let mut k := k
    for part in ["apart", "full", "pos", "share", "source", "frame", "valid"] do
      k := (← introNamed k s!"{name}_{part}").2
    k ← splitClaimHyp k hp name
    let posts ← k.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun (d : LocalDecl) =>
        let n := d.userName.toString
        if n.startsWith s!"{name}_" then some n else none
    let gs := [a, m, ap, wr, rd] ++ pres
    let some rest ← normHyps prog k posts.toArray | return gs
    let rest ← normMoved prog (← settle rest)
    return gs ++ (← walk prog helpers loop rest)
  | ``Cmd.loop =>
    -- Cmd.loop {σ R} test inv holds measure body post
    let name ← next "loop"
    let s ← fieldsOf args[7]!
    let some info ← isConstructorApp? s | throwError "go_mem_vcs: the variables of a loop are not known"
    let same ← kept info.name info.numParams info.numFields (mkApp (c.getArg! 6) (c.getArg! 7))
    let keep ← keepOf s same
    let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 c |>.set! 7 s))
    let [k, i, h, step] ← step g ``vc_loop [`kept, `init, `has, `step] (some (`keep, keep)) | return []
    closeKeep k
    let inits ← splitInv i name "init"
    let has ← splitHas prog h (Name.mkSimple name) "init_"
    let step ← step.replaceTargetDefEq (← instantiateMVars (← step.getType))
    let (_, step) ← introNamed step s!"{name}_world"
    let mut step ← introState step
    for part in ["frame", "valid", "apart", "full", "share", "inv"] do
      step := (← introNamed step s!"{name}_{part}").2
    let invs ← step.withContext do
      let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"{name}_inv") | pure step
      splitInvHyp step d.fvarId s!"{name}_inv"
    let hyps ← invs.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun (d : LocalDecl) =>
        let n := d.userName.toString
        if n.startsWith s!"{name}_" then some n else none
    let some step' ← normHyps prog invs hyps.toArray | return inits ++ has
    let (test, rest) ← andSplit step'
    tag test name "test"
    let (body, exit) ← andSplit rest
    let (_, body) ← introNamed body s!"{name}_continue"
    let (_, exit) ← introNamed exit s!"{name}_exit"
    let bs ← match ← normHyps prog body #[s!"{name}_continue"] with
      | some g => walk prog helpers (name :: loop) (← normMoved prog (← settle g))
      | none => pure []
    let es ← match ← normHyps prog exit #[s!"{name}_exit"] with
      | some g => walk prog helpers loop g
      | none => pure []
    return inits ++ has ++ test :: bs ++ es
  | ``Cmd.check =>
    -- Cmd.check {σ R} id e holds
    let number := match ← whnf (c.getArg! 2) with
      | .lit (.natVal n) => toString n
      | n => (n.nat?.map toString).getD ""
    let name ← unique s!"assert{number}"
    let (held, fact, k) ← if (← whnf (c.getArg! 4)).isAppOf ``Option.some then do
        let [ap, wr, rd, f, k] ← step g ``vc_check_held [`apart, `writes, `reads, `fact, `next] | return []
        tag ap name "apart"; tag wr name "writes"; tag rd name "reads"
        pure ([ap, wr, rd], f, k)
      else do
        let [f, k] ← step g ``vc_check [`fact, `next] | return []
        pure ([], f, k)
    let facts ← splitClaim fact
    tagClauses facts (Name.mkSimple name) "holds"
    let (h, k) ← introNamed k name
    let mut k := k
    unless held.isEmpty do
      for part in ["apart", "full", "pos"] do k := (← introNamed k s!"{name}_{part}").2
    k ← splitClaimHyp k h name "holds"
    let known := k
    let names ← known.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun (d : LocalDecl) =>
        let n := d.userName.toString
        if n == name || n.startsWith s!"{name}_" then some n else none
    let some rest ← normHyps prog known names.toArray | return held ++ facts
    return held ++ facts ++ (← walk prog helpers loop rest)
  | ``Cmd.brk =>
    let [k] ← step g ``vc_brk [`next] | return []
    walk prog helpers loop.tail k
  | ``Cmd.cont =>
    let [k] ← step g ``vc_cont [`next] | return []
    walk prog helpers loop k
  | ``Cmd.ret =>
    let [s, k] ← step g ``vc_ret [`safe, `next] | return []
    tag s "return" "safe"
    return s :: (← walk prog helpers loop k)
  | _ =>
    tag g "vc" "open"
    return [g]

-- A goal after the last command: the end of the function or of an iteration.
partial def finish (prog : Term) (helpers : Array String) (loop : List String) (g : MVarId)
    (t : Lean.Expr) : VcM (List MVarId) := g.withContext do
  if t.isAppOf ``Exit then
    let [h, p] ← step g ``Exit.mk [`has, `post] | return []
    let hs ← splitHas prog h .anonymous "ensures_"
    let (_, p) ← introNamed p "back"
    let (_, p) ← introNamed p "back_pos"
    let some p ← normHyps prog p #["back_pos"] | return hs
    let gs ← splitClaim p
    tagClauses gs .anonymous "ensures"
    return hs ++ gs
  if t.isAppOfArity ``And 2 then
    let name := loop.headD "loop"
    let (e, n) ← andSplit g
    e.refl
    let [k, i, h, d] ← step n ``Next.mk [`keep, `inv, `has, `decreases] | return []
    closeKeep k
    tag d name "decreases"
    let is ← splitInv i name "inv"
    let hs ← splitHas prog h (Name.mkSimple name) "inv_"
    return is ++ hs ++ [d]
  g.setTag `end
  return [g]

end

end GV.Mem.Vcs

-- State each structure projection as an application of its projection
-- function, the form a field written in a proof elaborates to. Unfolding
-- leaves some as primitive projections, which `omega` and `rw` would treat
-- as different terms.
def projApps (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun e => do
    if let .proj S i s := e then
      let fields := getStructureFields (← getEnv) S
      if h : i < fields.size then
        return .done (← mkProjection s fields[i])
    return .continue)

def foldProjs (g : MVarId) : MetaM MVarId := g.withContext do
  let hasProj (e : Lean.Expr) := (e.find? Lean.Expr.isProj).isSome
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if hasProj ty then g ← g.replaceLocalDeclDefEq d.fvarId (← projApps ty)
  let t ← instantiateMVars (← g.getType)
  if hasProj t then g ← g.replaceTargetDefEq (← projApps t)
  return g

-- `decide` for closed facts. Deciding a quantifier would enumerate its type,
-- such as all 64-bit words.
elab "go_mem_decide" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if (t.find? fun e => e.isAppOf ``Exists || (e.isForall && e.bindingBody!.hasLooseBVars)).isSome then
    throwError "go_mem_decide: the goal has a quantifier"
  evalTactic (← `(tactic| decide))

namespace GV.Mem.Replay

-- Store only choices between built-in procedures. Neither proof terms nor
-- tactic syntax cross the boundary between two elaborations.
inductive Route where
  | fact | arith | access | search | unfoldDefs
  deriving ToJson, FromJson

structure Plan where
  route : Route
  -- Index in the current leaf's list of closers. Some leaves close only
  -- after splitting further, so keep their place in the sequence too.
  leaves : Array (Option Nat)
  deriving ToJson, FromJson

structure Session where
  output : System.FilePath
  hints : Std.HashMap String Plan := {}
  preferred : Array (Option Nat) := #[]
  chosen : Array (Option Nat) := #[]

-- Lake runs a separate Lean process for each proof module. Only the private
-- project sets this directory. The Go driver publishes the new file after
-- a successful audit. A missing or unreadable cache just costs a search.
initialize registerTraceClass `goverify.replay
initialize session : IO.Ref (Option Session) ← IO.mkRef none

def start : TacticM Unit := do
  session.set none
  let some root ← IO.getEnv "GOVERIFY_REPLAY_DIR" | return
  let mod ← getMainModule
  unless !root.isEmpty && mod.getRoot == `Proof && mod != `Proof do return
  let path := modToFilePath root mod "strategies"
  let mut hints := {}
  try
    for line in (← IO.FS.lines path) do
      let .ok json := Json.parse line | continue
      let .ok (tag, plan) := fromJson? (α := String × Plan) json | continue
      hints := hints.insert tag plan
  catch _ => pure ()
  session.set (some { output := path.addExtension "next", hints })

def beginGoal (tag : Name) : IO (Option Plan) := do
  let some s ← session.get | return none
  let hint := s.hints[tag.toString]?
  session.set (some { s with chosen := #[], preferred := (hint.map (·.leaves)).getD #[] })
  return hint

def resetSteps : IO Unit :=
  session.modify fun s => s.map fun r => { r with preferred := #[], chosen := #[] }

def record (tag : Name) (route : Route) : IO Unit := do
  let some s ← session.get | return
  if tag.isAnonymous || tag.hasMacroScopes then return
  let plan : Plan := { route, leaves := s.chosen }
  try
    IO.FS.withFile s.output .append fun h => h.putStrLn (toJson (tag.toString, plan)).compress
  catch _ => pure ()

end GV.Mem.Replay

open GV.Mem.Vcs in
-- `go_mem_vcs program` states one tagged goal per verification condition.
elab "go_mem_vcs " prog:term : tactic => do
  -- Refer to the constant itself: a Go variable can have the same name.
  let prog : Term ← withMainContext do
    let e ← Lean.Elab.Term.elabTerm prog none
    return if let .const n _ := e then ⟨mkCIdent n⟩ else prog
  Replay.start
  provedShares.set {}
  lostValues.set ({}, false)
  evalTactic (← `(tactic| apply GV.Mem.total))
  withMainContext do
    let (fvars, g) ← (← getMainGoal).introN 6 [`world, `amount, `args, `o, `start, `deps]
    let program ← Lean.Elab.Term.elabTerm prog none
    let names ← mkAppM ``Program.argNames #[program]
    replaceMainGoal [← nameInputs g fvars[2]! names]
  withMainContext do
    let program ← Lean.Elab.Term.elabTerm prog none
    let helpers ← do
      let mut out := #[]
      let mut l ← whnf (← mkAppM ``Program.helperNames #[program])
      while l.isAppOfArity ``List.cons 3 do
        out := out.push ((getStringValue? (l.getArg! 1)).getD "call")
        l ← whnf (l.getArg! 2)
      pure out
    let g ← getMainGoal
    -- What the function may read and write, and that the parts are separate.
    let g ← g.withContext do
      let some d := (← getLCtx).findFromUserName? `start | throwError "go_mem_vcs: start"
      let start := d.toExpr
      let mut g := g
      for (n, l) in [("valid", ``Start.valid), ("apart", ``Start.apart), ("writes", ``Start.writes),
          ("shares", ``Start.reads), ("part", ``Start.part)] do
        g := (← g.note (Name.mkSimple n) (← mkAppM l #[start])).2
      let pos ← withLocalDeclD `l (mkConst ``Loc) fun l => do
        let ty ← inferType (← mkAppM ``Start.reads #[start, l])
        withLocalDeclD `h ty.bindingDomain! fun h => do
          mkLambdaFVars #[l, h] (← mkAppOptM ``Start.pos #[none, none, none, none, none, none, some start, some l, some h])
      g := (← g.note `reads pos).2
      pure g
    -- Each callee's interpretation, by name.
    setGoals [g]
    evalTactic (← `(tactic| simp only [$prog:term, and_true] at $(mkIdent `deps):ident))
    let g ← getMainGoal
    let g ← g.withContext do
      let some d := (← getLCtx).findFromUserName? `deps | pure g
      casesFacts g d.fvarId
    let some g ← normHyps prog g #["apart", "writes", "shares", "reads"] | return
    let (s, rest) ← andSplit g
    s.setTag `requires_safe
    let (_, rest) ← introNamed rest "requires"
    -- A precondition that never holds leaves only its own safety.
    let gs ← match ← normHyps prog rest #["requires"] with
      | some rest => (walk prog helpers [] rest).run' {}
      | none => pure []
    -- Each condition once, without its hypotheses.
    let mut out := #[]
    for g in s :: gs do
      if ← g.isAssigned then continue
      setGoals [g]
      evalTactic (← `(tactic| try $(← normTactic prog #[]):tactic))
      if let some g ← pure (← getGoals).head? then
        setGoals [← noteFits g #[← g.getType]]
        evalTactic (← `(tactic| try $(← wordTactic #[]):tactic))
      -- The target in the same lengths as the facts.
      if let some g ← pure (← getGoals).head? then
        let rules ← g.withContext do
          (← getLCtx).decls.toList.filterMapM fun
            | some d => do
              if d.isImplementationDetail then return none
              return if isSizeRule (← instantiateMVars d.type) then some (mkIdent d.userName) else none
            | none => return none
        unless rules.isEmpty do
          let rs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← rules.toArray.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
          evalTactic (← `(tactic| try simp only [$rs,*, Nat.reduceAdd, Nat.reduceSub]))
      -- Only cheap closers: `trivial` would unify against every hypothesis.
      evalTactic (← `(tactic| all_goals try first | exact True.intro | with_reducible rfl | with_reducible assumption | go_mem_decide))
      out := out ++ (← (← getGoals).toArray.mapM fun g => (foldProjs g : MetaM MVarId))
    setGoals out.toList

end

/-! ## Closing single named conditions

`go_mem_vcs` leaves one goal per condition. `go_mem_close` closes one goal
with directed steps or leaves it unchanged; `go_mem_step` closes the parts
it can and leaves the others as goals with their tags. Neither unfolds the
program or searches: each step applies a named lemma, a hypothesis or
`omega`. -/

section
open GV GV.Mem
open Lean Meta Elab Tactic

namespace GV.Mem.Close

-- Two propositions with the same head constant, or a head that is not a
-- constant, which unification may still match.
def sameHead (a b : Lean.Expr) : Bool :=
  match a.consumeMData.getAppFn, b.consumeMData.getAppFn with
  | .const x _, .const y _ => x == y
  | _, _ => true


attribute [go_mem_words_simp]
  GV.signed_word GV.signed_ofInt GV.Automation.signedWordAdd GV.Automation.signedLitAddWord GV.Automation.signedWordSub GV.Automation.wordMulLit GV.Automation.wordLitMul GV.Automation.natTmod GV.Automation.natTmodLit GV.Automation.addLitAdd GV.Automation.iteToInt GV.Automation.iteAdd GV.Automation.iteSub Nat.sub_zero Nat.mul_div_cancel Nat.mul_div_cancel_left GV.Automation.wordDivLit GV.Automation.wordRemLit Int.toNat_sub Int.toNat_natCast Int.natCast_nonneg GV.Automation.wordInj
  GV.Automation.wordLit GV.Automation.wordAddLit Int.bmod_eq_of_le Int.toNat_zero
  GV.Automation.signedIncLit GV.Automation.wordDecLit GV.Automation.wordToNat GV.Automation.toNatSucc GV.Automation.toNatMulCast GV.Automation.toNatAddCast Nat.max_eq_right
  Nat.max_eq_left Nat.max_le Nat.lt_min GV.Automation.wordEqZero Nat.le_refl Nat.zero_le
  Int.le_refl true_and and_true GV.Mem.Slice.at_fst GV.Mem.Ref.at_fst GV.Automation.maxSigned GV.Automation.minSigned
  GV.Mem.Fields.gather_prod GV.Mem.Fields.gather_unit
  GV.Automation.toNatMax GV.Mem.freshSlice_id GV.Mem.freshSlice_offset GV.Mem.freshSlice_size
  GV.Mem.freshSlice_capacity GV.Mem.freshSlice_nil GV.Mem.freshSlice_at GV.Mem.Slice.extend_id
  GV.Mem.Slice.extend_offset GV.Mem.Slice.extend_size GV.Mem.Slice.extend_capacity
  GV.Mem.Slice.extend_nil GV.Mem.Slice.extend_at GV.Mem.subslice_at GV.Mem.subslice_size
  GV.Mem.subslice_capacity GV.Mem.subslice_id GV.Mem.subslice_nil GV.Mem.subslice_region
  GV.Mem.Slice.as_id GV.Mem.Slice.as_offset GV.Mem.Slice.as_size GV.Mem.Slice.as_capacity GV.Mem.Slice.as_nil GV.Mem.Slice.as_at GV.Mem.Slice.as_region GV.Mem.Slice.as_as GV.Mem.Dict.as_nil GV.Mem.Dict.as_at GV.Mem.Dict.as_region
  GV.Mem.freshSlice_region GV.Mem.Slice.extend_region
  GV.Mem.World.alloc_next GV.Mem.World.write_own
  GV.Mem.World.write_full GV.Mem.World.write_heap GV.Mem.World.write_next GV.Mem.World.hold_heap GV.Mem.World.hold_own
  GV.Mem.World.hold_next GV.Mem.World.seen_heap GV.Mem.World.seen_own GV.Mem.World.seen_next
  GV.Mem.zeros_apply GV.Mem.listed_apply GV.Mem.copied_apply GV.Mem.Mem.dec_enc GV.Mem.Slice.at_eq_at
  GV.Mem.Ref.at_eq_at GV.Mem.Ref.new_nil GV.Mem.Dict.new_nil GV.Mem.Dict.new_id GV.Mem.Dict.new_at GV.Mem.noEntries_apply GV.Mem.Ref.new_id GV.Mem.Ref.new_at GV.Mem.cells_apply
  List.getD_cons_zero List.getD_cons_succ eq_self and_self ite_true ite_false Prod.mk.injEq Nat.lt_irrefl Nat.add_sub_cancel BitVec.add_sub_cancel not_false_eq_true not_true_eq_false
  Bool.true_eq_false Bool.false_eq_true GV.Automation.trueEqBeq GV.Automation.falseEqBeq true_or or_true false_or or_false false_implies
  true_implies beq_self_eq_true beq_iff_eq beq_eq_false_iff_ne ne_eq
  Int.ofNat_eq_coe Nat.add_zero Nat.zero_add GV.Mem.Slice.getD_contents GV.Mem.getD_view GV.Mem.subslice_fresh GV.Mem.subslice_subslice GV.Mem.World.hold_own GV.Mem.World.hold_heap GV.Mem.byteString_safe GV.Mem.byteString_length GV.Mem.byteString_getD GV.low_natural false_and and_false exists_false not_false_eq_true GV.getD_take
  Nat.min_eq_left Nat.min_eq_right

-- The measure of a recursive call is tested in two steps.
@[go_mem_words_simp] theorem test_and {p q : Prop} [Decidable p] [Decidable q] :
    ((if p then decide q else false) = true) ↔ p ∧ q := by by_cases p <;> simp [*]

-- Evaluate the target, or the given hypotheses: words of naturals as
-- naturals, fresh slices, views, extended slices, written and allocated
-- worlds, with the bounds of the slices it names.
syntax "go_mem_words" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| go_mem_words $[$loc]?) => `(tactic| (
    go_mem_bounds
    try simp (config := { contextual := true }) (disch := go_mem_slice_side) only [go_mem_words_simp, Int.reduceToNat, BitVec.reduceAdd, Nat.reduceAdd, BitVec.reduceToInt, Int.reduceLE, Int.reduceLT, ↓reduceIte, Nat.reduceEqDiff] $[$loc]?))

-- Word and length arithmetic on the target.
macro "go_mem_arith" : tactic => `(tactic| (
  try go_mem_words
  first | done | omega))

-- A conjunct of a hypothesis states the goal, possibly for all values of
-- some variables and under premises that arithmetic or a hypothesis proves.
partial def factClose (g : MVarId) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    for (p, ty) in (← (← conjunctsOf d.toExpr d.type).mapM fun (p, ty) => conclusions p ty).flatten do
      -- Only a conclusion with the goal's head can state it.
      unless sameHead ty.getForallBody t do continue
      let saved ← saveState
      try
        -- Reduction would open a negation or a separation too.
        let (xs, _, body) ← if t.isAppOfArity ``Not 1 || t.isAppOfArity ``Sep 2 then forallMetaTelescope ty
          else forallMetaTelescopeReducing ty
        if ← withReducible (isDefEq body t) then
          g.assign (mkAppN p xs)
          let mut ok := true
          for x in xs do
            if ← x.mvarId!.isAssigned then continue
            unless ← isProp (← inferType x) do ok := false; break
            let saved' ← saveState
            setGoals [x.mvarId!]
            try
              evalTactic (← `(tactic| first | with_reducible assumption | go_mem_arith))
              unless (← getGoals).isEmpty do ok := false
            catch _ => ok := false
            unless ok do saved'.restore; break
          if ok then return true
      catch _ => pure ()
      saved.restore
  return false
where
  -- A fact with premises can conclude several things at once.
  conclusions (p t : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
    unless t.isForall && t.getForallBody.consumeMData.isAppOfArity ``And 2 do return #[(p, t)]
    forallTelescope t fun xs body => do
      (← conjunctsOf (mkAppN p xs) body).mapM fun (q, ty) =>
        return (← mkLambdaFVars xs q, ← mkForallFVars xs ty)
  conjunctsOf (p t : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
    let t := (← instantiateMVars t).consumeMData
    if t.isAppOfArity ``And 2 then
      return (← conjunctsOf (← mkAppM ``And.left #[p]) (t.getArg! 0)) ++
        (← conjunctsOf (← mkAppM ``And.right #[p]) (t.getArg! 1))
    return #[(p, t)]

elab "go_mem_fact" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  unless ← factClose g do throwError "go_mem_fact: no hypothesis states the goal"
  setGoals rest

-- Declared here, defined after `go_mem_access`: a location outside a region.
syntax "go_mem_outside" : tactic

-- The side conditions of a permission: a location in a region, an index
-- below a bound, a validity fact.
-- A pointer lies in the region of a borrow that names it, among several.
syntax "go_mem_member" : tactic
macro_rules
  | `(tactic| go_mem_member) => `(tactic| first
    | exact ⟨by first | with_reducible assumption | with_reducible rfl | go_mem_fact, by with_reducible exact GV.Mem.Ref.at_fst⟩
    | ((with_reducible apply Or.inl); go_mem_member)
    | ((with_reducible apply Or.inr); go_mem_member))

syntax "go_mem_side" : tactic
macro_rules | `(tactic| go_mem_side) => `(tactic| first
  | with_reducible assumption
  -- The empty region of a call that writes nothing.
  | with_reducible exact not_false
  | go_mem_fact
  | go_mem_outside
  -- A variable location in the region of one of several borrows.
  | exact Or.inl (by with_reducible assumption)
  | exact Or.inr (by with_reducible assumption)
  | exact Or.inr (Or.inl (by with_reducible assumption))
  | exact Or.inr (Or.inr (by with_reducible assumption))
  | (simp only [GV.Mem.Ref.region_at, GV.Mem.Ref.region_pair, GV.Mem.Ref.field_at, GV.Mem.Ref.field_pair, GV.Mem.Ref.new_nil, GV.Mem.Dict.new_nil, GV.Mem.Dict.new_id, GV.Mem.Dict.new_at, GV.Mem.noEntries_apply,
      GV.Mem.Ref.new_id, GV.Mem.Slice.region_at_iff, GV.Mem.Dict.region, GV.Mem.Dict.new_at, and_self, Int.toNat_natCast,
      GV.Mem.Slice.at_eq_at, GV.Mem.Ref.at_eq_at, true_and, and_true]
     first
       | done
       | with_reducible assumption
       | go_mem_fact
       | (refine ⟨?_, ?_⟩ <;> first | with_reducible assumption | exact GV.Mem.Slice.nil_false (by go_mem_arith) | go_mem_arith)
       | (refine ⟨?_, ?_, ?_⟩ <;> first | with_reducible assumption | exact GV.Mem.Slice.nil_false (by go_mem_arith) | go_mem_arith)
       | exact GV.Mem.Slice.nil_false (by go_mem_arith)
       | (refine Or.inl ?_; first | with_reducible assumption | go_mem_fact | exact GV.Mem.Slice.nil_false (by go_mem_arith))
       | (refine Or.inr ⟨?_, ?_, ?_⟩ <;> first | with_reducible assumption | exact GV.Mem.Slice.nil_false (by go_mem_arith) | go_mem_arith)
       | go_mem_arith)
  | (with_reducible refine GV.Mem.Slice.region_mono (by assumption) ?_ ?_ <;> go_mem_arith)
  | go_mem_member
  | (with_reducible (repeat' first | assumption | apply GV.Mem.valid_write | apply GV.Mem.valid_alloc); done)
  | go_mem_arith
  -- One of any number of borrows.
  | (with_reducible refine Or.inl ?_; go_mem_side)
  | (with_reducible refine Or.inr ?_; go_mem_side))

-- Run a tactic on `g` alone; return the goals it leaves, or none if it fails.
def runOn (g : MVarId) (tac : TSyntax `tactic) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  setGoals [g]
  try
    -- Fail, rather than log an error and continue, when a term does not fit
    -- or a bulleted step fails.
    Term.withoutErrToSorry (Tactic.withoutRecover (evalTactic tac))
    return some (← getGoals)
  catch _ =>
    saved.restore
    return none

-- Whether `go_mem_held` is looking for the objects that a share keeps alive.
def findingHeld : MetaM Bool := return (← getOptions).getBool `goverify.findingHeld

-- What a search depends on: its tactic, the target and the hypotheses. Only
-- named tactics count, whose meaning does not depend on their arguments.
def searchKey (g : MVarId) (tac : TSyntax `tactic) : MetaM (Option UInt64) := g.withContext do
  unless tac.raw.getNumArgs == 1 && tac.raw[0].isAtom do return none
  let target ← instantiateMVars (← g.getType)
  if target.hasExprMVar then return none
  let mut key := mixHash (mixHash (hash tac.raw.getKind) (hash (← findingHeld))) target.hash
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      key := mixHash key (mixHash (hash d.fvarId) (← instantiateMVars d.type).hash)
  return some key

-- A step that exceeds the recursion depth fails like any other. Running out
-- of heartbeats still stops the proof. A search that failed on the same goal
-- before is not repeated.
def closes (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let key ← searchKey g tac
  if let some key := key then
    if (← failedSearches.get).contains key then return false
  let saved ← saveState
  let (known, skipped) ← lostValues.get
  lostValues.set (known, false)
  let done ← tryCatchRuntimeEx (return (← runOn g tac) matches some []) fun ex => do
    if ex.isMaxRecDepth then return false else throw ex
  let (known, skippedNow) ← lostValues.get
  lostValues.set (known, skipped || skippedNow)
  unless done do
    saved.restore
    -- A search that skipped a value may succeed when it is tried again.
    if let some key := key then
      unless skippedNow do failedSearches.modify (·.insert key)
  return done

-- The bytes that `e` is computed from, such as `b` in `table[b >> 4]`, if it
-- depends on nothing else.
partial def bytesOf (e : Lean.Expr) (found : Array Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  if !e.hasFVar || found.contains e then return some found
  if e.hasLooseBVars then return none
  if ← isByte e then
    let computed := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd,
      ``HOr.hOr, ``HXor.hXor, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft, ``Complement.complement,
      ``BitVec.ushiftRight, ``BitVec.sshiftRight, ``BitVec.shiftLeft, ``BitVec.ofNat, ``ite, ``GV.eval]
    unless computed.any e.isAppOf || e.isAppOfArity ``List.getD 4 && !(e.getArg! 1).hasFVar do
      return some (found.push e)
  match e with
  | .app .. =>
    let mut out := found
    for a in e.getAppArgs do
      let some more ← bytesOf a out | return none
      out := more
    if e.getAppFn.hasFVar then return none
    return some out
  | .mdata _ e => bytesOf e found
  | .forallE _ p q _ =>
    -- An implication between two facts.
    if q.hasLooseBVars then return none
    unless ← Meta.isProp p do return none
    let some more ← bytesOf p found | return none
    bytesOf q more
  | _ => return none
where
  isByte (e : Lean.Expr) : MetaM Bool := do
    let ty ← instantiateMVars (← inferType e)
    return ty.isAppOfArity ``BitVec 1 && (ty.getArg! 0).nat? == some 8

-- A fact about a single byte, given what the context says about this byte
-- alone: evaluate it for all 256 values.
elab "go_mem_byte" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some #[b] ← bytesOf t #[] | throwError "go_mem_byte: not a fact about one byte"
    let mut hyps := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if (← bytesOf ty #[]) == some #[b] then hyps := hyps.push (d.toExpr, ty)
    let all ← hyps.foldrM (fun (_, ty) t => mkArrow ty t) t
    let p := Lean.mkLambda `b .default (← inferType b) (← kabstract all b)
    let every ← mkConstWithFreshMVarLevels ``GV.Automation.everyByte
    let (args, _, _) ← forallMetaTelescope (← inferType every)
    args[0]!.mvarId!.assign p
    args[2]!.mvarId!.assign b
    let goal ← args[1]!.mvarId!.change (← instantiateMVars (← args[1]!.mvarId!.getType)).headBeta
    unless ← closes goal (← `(tactic| (intro i; revert i; decide +kernel))) do throwError "go_mem_byte: false for some byte"
    g.assign (mkAppN (mkAppN every args) (hyps.map (·.1)))
  setGoals rest

-- Close every goal of `gs` with `side`, or fail.
def allSide (gs : List MVarId) : TacticM Bool := do
  for g in gs do
    unless ← g.isAssigned do
      unless ← closes g (← `(tactic| go_mem_side)) do return false
  return true

-- Apply `lemma` to `g` with `h` as its argument number `pos`, counting
-- from zero over all arguments.
def applyWith (g : MVarId) (lemma : Name) (pos : Nat) (h : Lean.Expr) : MetaM (List MVarId) := do
  let c ← mkConstWithFreshMVarLevels lemma
  let (args, _, _) ← forallMetaTelescopeReducing (← inferType c) (some (pos + 1))
  unless ← isDefEq args[pos]! h do throwError "applyWith: argument"
  g.apply (mkAppN c args)

-- What a proof asks of a location: the full share, some share, or the amount
-- that a read comes with.
inductive Permission where
  | full | some | part
  deriving BEq

-- The world and location of a permission goal `w.full l`, `0 < w.own l` or
-- `q l ≤ w.own l`. Shares that no world holds, as `0 < lent l`, have none.
def permission? (t : Lean.Expr) : Option (Permission × Option Lean.Expr × Lean.Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``World.full 2 then some (.full, some (t.getArg! 0), t.getArg! 1)
  else if (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4) && (t.getArg! 0).isConstOf ``Rat then
    let own := (t.getArg! 3).consumeMData
    let kind := if t.isAppOf ``LT.lt then Permission.some else .part
    if own.isAppOfArity ``World.own 2 then some (kind, some (own.getArg! 0), own.getArg! 1)
    else if own.isApp && own.getAppFn.isFVar && kind == .some then some (kind, none, own.appArg!)
    else none
  else none

-- How many calls and stores a permission or a value is followed back. Each
-- step leads to an earlier world, so the bound only cuts off long bodies.
def frameDepth := 32

-- A proof of this share from an earlier search, if its hypotheses are here.
-- Going back to an earlier state can have removed a lemma that `simp` made for it.
def provedShare? (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let ctx ← getLCtx
  let env ← getEnv
  return ((← provedShares.get).getD t []).find? fun p =>
    !p.hasAnyFVar (!ctx.contains ·) && p.getUsedConstants.all env.contains

mutual

-- Prove a permission and remember the proof. Permissions of one location in
-- many worlds build on each other.
partial def access (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then return ← searchAccess g fuel
  if let some p ← provedShare? t then
    g.assign p
    return true
  unless ← searchAccess g fuel do return false
  let p ← instantiateMVars (mkMVar g)
  unless p.hasExprMVar do
    provedShares.modify fun m => m.insert t (p :: (m.getD t []).take 3)
  return true

-- Prove a permission by a hypothesis that grants it for a region, or by a
-- frame from an earlier world.
partial def searchAccess (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  if fuel == 0 then return false
  let t ← instantiateMVars (← g.getType)
  let some (kind, w?, _) := permission? t | return false
  -- Close the premises of a lemma: permissions of an earlier world, others
  -- as side conditions.
  let premises (gs : List MVarId) (fuel : Nat) : TacticM Bool := do
    for g' in gs do
      if ← g'.isAssigned then continue
      let t' := (← instantiateMVars (← g'.getType)).headBeta
      let g' ← g'.replaceTargetDefEq t'
      if (permission? t').isSome then
        unless ← access g' fuel do return false
      -- What a call returns is as large as what the caller had before, if it
      -- had anything.
      else if t'.isForall && (permission? t'.getForallBody).isSome then
        unless ← access (← g'.intros).2 fuel do return false
      else unless ← allSide [g'] do return false
    return true
  let attempt (lemma : MetaM (List MVarId)) (fuel := fuel - 1) : TacticM Bool := do
    let saved ← saveState
    try if ← premises (← lemma) fuel then return true
    catch _ => pure ()
    saved.restore
    return false
  -- A hypothesis whose conclusion is this permission.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (kind', w'?, _) := permission? ty.getForallBody | continue
    unless kind' == kind do continue
    -- Do not compare shares of two worlds: that would unfold the numbers.
    if let (some w, some w') := (w?, w'?) then
      unless w'.hasLooseBVars || (← withReducible (isDefEq w w')) do continue
    let saved ← saveState
    try if ← premises (← g.apply d.toExpr) (fuel - 1) then return true
    catch _ => pure ()
    saved.restore
  let some w := w? | return false
  let by_ (lemma : Name) : MetaM (List MVarId) := do g.apply (← mkConstWithFreshMVarLevels lemma)
  -- A full share is enough for any use. Look for a hypothesis that grants it
  -- before going back to earlier worlds.
  let full := by_ (if kind == .some then ``World.full_pos else ``World.full_part)
  if kind != .full then
    if ← attempt full (min 1 (fuel - 1)) then return true
  let wt := (← instantiateMVars w).consumeMData
  -- A write keeps every share.
  if wt.isAppOfArity ``World.write 3 then
    if ← attempt (by_ (match kind with
      | .full => ``World.write_keeps_full | .some => ``World.write_keeps_own | .part => ``World.write_keeps_part)) then
      return true
  -- An allocation grants its new object in full, and keeps the shares of
  -- existing objects.
  if wt.isAppOfArity ``World.alloc 2 then
    if kind != .part then
      if ← attempt (by_ (if kind == .full then ``World.alloc_new_full else ``World.alloc_new_own)) then
        return true
    if ← attempt (by_ (match kind with
      | .full => ``World.alloc_keeps_full | .some => ``World.alloc_keeps_own | .part => ``World.alloc_keeps_part)) then
      return true
  -- A frame from an earlier world, which keeps existing shares unless a call
  -- took them.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Frame 4 do continue
    unless ← isDefEq (ty.getArg! 3) w do continue
    if ← attempt (applyWith g (match kind with
      | .full => ``Frame.keeps_full | .some => ``Frame.keeps_own | .part => ``Frame.keeps_part) (if kind == .part then 6 else 5) d.toExpr) then
      return true
  if kind != .full then
    if ← attempt full then return true
  return false

end

-- Substitute the definitions of worlds. This comes before the values, since
-- a fact about a read can define a value in terms of the world it is in.
partial def substWorlds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``World do continue
    let .fvar x := (ty.getArg! 2).consumeMData | continue
    if (ty.getArg! 1).containsFVar x then continue
    let g' ← try pure (some (← substCore g d.fvarId (symm := true)).2) catch _ => pure none
    if let some g' := g' then return ← substWorlds g'
  return g

elab "go_mem_access" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let saved ← saveState
  -- Writes and allocations keep shares: state the permission in an
  -- earlier world first.
  setGoals [← substWorlds g]
  evalTactic (← `(tactic| try subst_vars))
  evalTactic (← `(tactic| try simp only [GV.Mem.World.write_own, GV.Mem.World.write_full, GV.Mem.World.hold_own]))
  let g ← getMainGoal
  if ← access g frameDepth then
    setGoals rest
  -- A share of the new object of an allocation.
  else
    let newObject ← `(tactic| (simp (disch := omega) only [if_true, GV.Mem.World.alloc_own,
      GV.Mem.World.alloc_full, GV.Mem.Slice.at_fst, GV.Mem.Slice.extend_id, GV.Mem.freshSlice_id,
      GV.Mem.Slice.extend_at, GV.Mem.freshSlice_at, ↓reduceIte, GV.Mem.one_pos]; done))
    if ← closes g newObject then
      setGoals rest
      return
    saved.restore
    throwError "go_mem_access: no grant for this permission"

-- Close the premises of an instantiated fact: a permission by a grant, the
-- others as side conditions.
def premises (gs : List MVarId) : TacticM Bool := do
  for g in gs do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    if (permission? t).isSome then
      let saved ← saveState
      unless ← access g frameDepth do
        saved.restore
        unless ← allSide [g] do return false
    else unless ← allSide [g] do return false
  return true

-- The pointers whose locations or identities the goal and the hypotheses
-- mention, other than new objects.
def pointers (g : MVarId) : MetaM (Array Lean.Expr) := g.withContext do
  let out ← IO.mkRef (#[] : Array Lean.Expr)
  let visit := fun e : Lean.Expr => e.forEach fun t => do
    let p? := if t.isAppOfArity ``Ref.at 3 then some (t.getArg! 1)
      else if t.isAppOfArity ``Ref.id 2 then some (t.getArg! 1) else none
    if let some p := p? then
      unless p.hasLooseBVars || p.isAppOf ``Ref.new || (← out.get).contains p do
        out.modify (·.push p)
  visit (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then visit (← instantiateMVars d.type)
  out.get

-- The facts a proof `p : t` contains: its conjuncts, recursively.
partial def conjuncts (p t : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  if t.isAppOfArity ``And 2 then
    let l ← conjuncts (← mkAppM ``And.left #[p]) (t.getArg! 0)
    let r ← conjuncts (← mkAppM ``And.right #[p]) (t.getArg! 1)
    return l ++ r
  return #[(p, t)]

-- State for each pointer that it exists in the first world that has a share
-- of it. Two such facts tell objects apart.
def heldPointers (g : MVarId) : TacticM MVarId := do
  let mut g := g
  let ps ← pointers g
  if ps.isEmpty then return g
  let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
  for p in ps do
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← g.withContext do instantiateMVars d.type
      unless ty.isAppOfArity ``World.valid 1 do continue
      let saved ← saveState
      let found ← g.withContext do
        let pos ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LT.lt #[← mkNumeral (mkConst ``Rat) 0, ← mkAppM ``World.own #[ty.getArg! 0, ← mkAppM ``Ref.at #[p, mkNatLit 0]]])
        if ← access pos.mvarId! 3 then
          let proof ← mkAppM ``Ref.id_held #[d.toExpr, pos]
          return some (← instantiateMVars proof, ← inferType proof)
        return none
      if let some (proof, fact) := found then
        g := (← g.note `held proof fact).2
        break
      saved.restore
  -- The outcome of a comparison of two objects.
  for d in decls do
    if d.isImplementationDetail then continue
    let facts ← g.withContext do
      let ty ← instantiateMVars d.type
      if ← isProp ty then conjuncts d.toExpr ty else return #[]
    for (h, ty) in facts do
      unless ty.isAppOfArity ``Not 1 do continue
      let some (ref, p, q) := (ty.getArg! 0).eq? | continue
      unless ref.isAppOfArity ``Ref 1 do continue
      let saved ← saveState
      let found ← g.withContext do
        let nonnil : Lean.Expr → TacticM (Option Lean.Expr) := fun p => do
          let m ← mkFreshExprSyntheticOpaqueMVar
            (← mkEq (← mkAppM ``Ref.nil #[p]) (mkConst ``Bool.false))
          let ok ← closes m.mvarId! (← `(tactic| first | with_reducible assumption | go_mem_fact))
          return if ok then some m else none
        let some hp ← nonnil p | return none
        let some hq ← nonnil q | return none
        let proof ← mkAppM ``Ref.id_ne #[h, hp, hq]
        return some (← instantiateMVars proof, ← inferType proof)
      if let some (proof, fact) := found then
        g := (← g.note `compared proof fact).2
      else saved.restore
  return g

-- The same for each slice that a permission names and that has elements.
def heldSlices (g : MVarId) : TacticM MVarId := do
  let regions ← g.withContext do
    let out ← IO.mkRef (#[] : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ty.isForall && (permission? ty.getForallBody).isSome do continue
      ty.forEach fun e => do
        if e.isAppOfArity ``Slice.region 5 then
          let (s, lo, hi) := (e.getArg! 1, e.getArg! 2, e.getArg! 3)
          unless s.hasLooseBVars || lo.hasLooseBVars || hi.hasLooseBVars || (← out.get).any (·.1 == s) do
            out.modify (·.push (s, lo, hi))
    out.get
  let mut g := g
  for (s, lo, hi) in regions do
    let saved ← saveState
    let nonempty : Lean.Expr ← g.withContext do
      mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[← mkAppM ``Int.toNat #[lo], ← mkAppM ``Int.toNat #[hi]])
    unless ← closes nonempty.mvarId! (← `(tactic| go_mem_arith)) do
      saved.restore
      continue
    let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← g.withContext do instantiateMVars d.type
      unless ty.isAppOfArity ``World.valid 1 do continue
      let saved ← saveState
      let found ← g.withContext do
        let pos ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LT.lt #[← mkNumeral (mkConst ``Rat) 0, ← mkAppM ``World.own #[ty.getArg! 0,
            ← mkAppM ``Slice.at #[s, ← mkAppM ``Int.toNat #[lo]]]])
        if ← access pos.mvarId! 2 then
          let proof ← mkAppM ``Slice.id_held #[d.toExpr, pos]
          return some (← instantiateMVars proof, ← inferType proof)
        return none
      if let some (proof, fact) := found then
        g := (← g.note `held proof fact).2
        break
      saved.restore
  return g

-- `h` says where each location of a region comes from. State it for the
-- object that the region belongs to: `w.next ≤ p.id`, or one of the objects
-- that a call was lent.
def originOf (g : MVarId) (h : Lean.Expr) : TacticM MVarId := do
  let saved ← saveState
  let found ← g.withContext do
    let ty ← instantiateMVars (← inferType h)
    let .forallE _ dom body _ := ty | return none
    unless dom.isConstOf ``Loc && body.isForall do return none
    let region := body.bindingDomain!.consumeMData
    unless (body.getForallBody.find? (·.isConstOf ``World.next)).isSome do return none
    let bool ← `(tactic| first | with_reducible assumption | go_mem_fact | exact GV.Mem.Slice.nil_false (by go_mem_arith) | go_mem_arith)
    if region.isAppOfArity ``Ref.region 3 then
      let p := region.getArg! 1
      let nonnil ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``Ref.nil #[p]) (mkConst ``Bool.false))
      unless ← closes nonnil.mvarId! bool do return none
      return some (mkApp2 h (← mkAppM ``Ref.at #[p, mkNatLit 0]) (← mkAppM ``Ref.at_region #[nonnil, mkNatLit 0]))
    if region.isAppOfArity ``Slice.region 5 then
      let s := region.getArg! 1
      let (lo, hi) := (region.getArg! 2, region.getArg! 3)
      let at_ ← mkAppM ``Slice.at #[s, ← mkAppM ``Int.toNat #[lo]]
      let inside ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Slice.region #[s, lo, hi, at_])
      unless ← closes inside.mvarId! (← `(tactic| go_mem_side)) do return none
      return some (mkApp2 h at_ inside)
    return none
  let some proof := found | saved.restore; return g
  let proof ← instantiateMVars proof
  let g' := (← g.note `origin proof (← g.withContext do instantiateMVars (← inferType proof))).2
  match ← runOn g' (← `(tactic| simp only [GV.Mem.Slice.region, GV.Mem.Ref.region, GV.Mem.Slice.at, GV.Mem.Ref.at] at $(mkIdent `origin):ident)) with
    | some [g''] => return g''
    | _ => return g'

-- `h` says that two regions have no common location. State it for their
-- objects and positions.
def apartOf (g : MVarId) (h : Lean.Expr) : TacticM MVarId := do
  let saved ← saveState
  let found ← g.withContext do
    let ty ← instantiateMVars (← inferType h)
    unless ty.isAppOfArity ``Sep 2 do return none
    let (a, b) := (ty.getArg! 0, ty.getArg! 1)
    let object (r : Lean.Expr) : Option (Bool × Lean.Expr) :=
      if r.isAppOfArity ``Ref.region 2 then some (true, r.appArg!)
      else if r.isAppOfArity ``Slice.region 4 then some (false, r.getArg! 1) else none
    let some (refA, x) := object a | return none
    let some (refB, y) := object b | return none
    let nonnil (ref : Bool) (e : Lean.Expr) : TacticM (Option Lean.Expr) := do
      let m ← mkFreshExprSyntheticOpaqueMVar
        (← mkEq (← mkAppM (if ref then ``Ref.nil else ``Slice.nil) #[e]) (mkConst ``Bool.false))
      let ok ← closes m.mvarId! (← `(tactic| (first
        | with_reducible assumption
        | go_mem_fact
        | exact GV.Mem.Slice.nil_false (by go_mem_arith))))
      return if ok then some m else none
    let some hx ← nonnil refA x | return none
    let some hy ← nonnil refB y | return none
    let below (r : Lean.Expr) : TacticM (Option Lean.Expr) := do
      let m ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``LT.lt #[← mkAppM ``Int.toNat #[r.getArg! 2], ← mkAppM ``Int.toNat #[r.getArg! 3]])
      return if ← closes m.mvarId! (← `(tactic| go_mem_arith)) then some m else none
    match refA, refB with
    | true, true => return some (← mkAppM ``Ref.sep_id #[h, hx, hy])
    | false, false => return some (← mkAppM ``Slice.sep_ranges #[h, hx, hy])
    | false, true =>
      let some lt ← below a | return none
      return some (← mkAppM ``Slice.sep_ref #[h, hx, hy, lt])
    | true, false =>
      let some lt ← below b | return none
      return some (← mkAppM ``Slice.sep_ref #[← mkAppM ``Sep.symm #[h], hy, hx, lt])
  let some proof := found | saved.restore; return g
  let proof ← instantiateMVars proof
  let g' := (← g.note `separate proof).2
  match ← runOn g' (← `(tactic| simp only [Int.toNat_natCast, Int.toNat_zero, Nat.add_zero] at $(mkIdent `separate):ident)) with
    | some [g''] => return g''
    | _ => return g'

-- Note the order of allocation identities: each frame's `next` grows, and
-- what a call returns is new or was lent to it.
elab "go_mem_held" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let mut g := g
  let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars d.type
    if ty.isAppOfArity ``Frame 4 then
      let p ← g.withContext do mkAppM ``Frame.next_le #[d.toExpr]
      g := (← g.note `next_le p).2
    else if ty.isForall then g ← originOf g d.toExpr
    else if (ty.find? (·.isConstOf ``Sep)).isSome then
      for (h, _) in ← g.withContext (conjuncts d.toExpr ty) do g ← apartOf g h
  -- The searches for shares come here again. They get by without the objects
  -- that this very step looks for, or every search would start all others.
  unless ← findingHeld do
    let start := g
    g ← withOptions (·.setBool `goverify.findingHeld true) do heldSlices (← heldPointers start)
  setGoals (g :: rest)

/-! ### Locations -/

-- Close `¬ a = b` for locations of two regions that a hypothesis keeps apart.
def differ (g : MVarId) : TacticM Bool := g.withContext do
  let side ← `(tactic| go_mem_side)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless (ty.find? (·.isConstOf ``Sep)).isSome && (← isProp ty) do continue
    for (h, ty) in ← conjuncts d.toExpr ty do
      for lemma in [``Sep.ne, ``Sep.ne'] do
        let saved ← saveState
        try
          let (xs, _, body) ← forallMetaTelescope ty
          unless body.isAppOfArity ``Sep 2 do throwError "sep"
          let gs ← g.apply (← mkAppM lemma #[mkAppN h xs])
          let mut ok := true
          for m in gs ++ (xs.map (·.mvarId!)).toList do
            if ← m.isAssigned then continue
            unless ← closes (← m.change (← instantiateMVars (← m.getType)).headBeta) side do ok := false; break
          if ok then return true
        catch _ => pure ()
        saved.restore
  return false

-- The first `if a = b then …` in `t` that compares two locations, or two
-- positions of one slice.
def sameLocation? (t : Lean.Expr) (ty := ``Loc) : Option Lean.Expr :=
  t.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars &&
    (e.getArg! 1).isAppOfArity ``Eq 3 && ((e.getArg! 1).getArg! 0).isConstOf ty

-- A read after a write to a location in a separate region: the read sees
-- the earlier value.
def readApart (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let some e := sameLocation? (← instantiateMVars (← g.getType)) | return none
  let saved ← saveState
  let no ← mkFreshExprSyntheticOpaqueMVar (mkNot (e.getArg! 1))
  if ← differ no.mvarId! then
    let g' := (← g.note `apart_ (← instantiateMVars no)).2
    if let some [g'] ← runOn g' (← `(tactic| simp only [if_neg $(mkIdent `apart_)])) then
      return some (← g'.withContext do
        let some d := (← getLCtx).findFromUserName? `apart_ | return g'
        g'.clear d.fvarId)
  saved.restore
  return none

-- Facts about one location that can't all hold: the context says that the
-- location lies in several regions. Close the goal `False`.
partial def clash (g : MVarId) (l : Lean.Expr) (fuel : Nat) : TacticM Bool := g.withContext do
  -- What is known about `l`.
  let mut known := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData.headBeta
    unless ty.isApp && ty.appArg! == l || ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Exists 2 do continue
    if ty.isAppOf ``Not then continue
    if ty.isAppOfArity ``Or 2 && ((ty.getArg! 0).find? (· == l)).isSome then
      let gs ← g.cases d.fvarId
      for s in gs do unless ← clash s.mvarId l fuel do return false
      return true
    if (ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2) && (ty.find? (· == l)).isSome then
      let gs ← g.cases d.fvarId
      for s in gs do unless ← clash s.mvarId l fuel do return false
      return true
    if ty.isApp && ty.appArg! == l then known := known.push (d, ty.appFn!)
  -- Two regions that a hypothesis keeps apart.
  let inside ← `(tactic| go_mem_side)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless (ty.find? (·.isConstOf ``Sep)).isSome && (← isProp ty) do continue
    for (h, ty) in ← conjuncts d.toExpr ty do
      for (held, r, pos) in known.flatMap fun (d, r) => #[(d, r, true), (d, r, false)] do
        let saved ← saveState
        try
          let (xs, _, body) ← forallMetaTelescope ty
          unless body.isAppOfArity ``Sep 2 do throwError "sep"
          let side := body.getArg! (if pos then 0 else 1)
          -- The same region, or a larger one of the same slice.
          let mut wider := #[]
          unless ← withReducible (isDefEq side r) do
            let side := (← instantiateMVars side).eta
            unless side.isAppOfArity ``Slice.region 4 && r.isAppOfArity ``Slice.region 4 do throwError "sep"
            unless ← withReducible (isDefEq (side.getArg! 1) (r.getArg! 1)) do throwError "sep"
            let mono ← mkAppOptM ``Slice.region_mono
              #[none, none, none, none, some (side.getArg! 2), some (side.getArg! 3), none, some held.toExpr]
            let (bounds, _, _) ← forallMetaTelescope (← inferType mono)
            for m in bounds do
              unless ← closes m.mvarId! (← `(tactic| first | omega | go_mem_arith)) do throwError "sep"
            wider := #[mkAppN mono bounds]
          let a ← mkFreshExprSyntheticOpaqueMVar (mkApp (body.getArg! 0) l).headBeta
          let b ← mkFreshExprSyntheticOpaqueMVar (mkApp (body.getArg! 1) l).headBeta
          if let some p := wider[0]? then (if pos then a else b).mvarId!.assign p
          let mut ok := true
          for m in #[a, b] ++ xs do
            if ← m.mvarId!.isAssigned then continue
            unless ← closes m.mvarId! inside do ok := false; break
          if ok then
            g.assign (mkAppN (mkAppN h xs) #[l, a, b])
            return true
        catch _ => pure ()
        saved.restore
  -- Where a location that a call returned comes from.
  if fuel > 0 then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ dom body _ ← instantiateMVars d.type | continue
      unless dom.isConstOf ``Loc && body.isForall do continue
      unless (body.getForallBody.find? (·.isConstOf ``World.next)).isSome do continue
      let premise := body.bindingDomain!.instantiate1 l
      let m ← mkFreshExprSyntheticOpaqueMVar premise
      let saved ← saveState
      if ← closes m.mvarId! inside then
        let p := mkApp2 d.toExpr l m
        let (_, g') ← g.note `from_ (← instantiateMVars p) ((body.instantiate1 l).bindingBody!.instantiate1 m).headBeta
        let g' ← g'.tryClear d.fvarId
        if ← clash g' l (fuel - 1) then return true
      saved.restore
  -- Different objects, or different parts of one object. A location with a
  -- share existed in that world.
  let mut g := g
  let decls := (← getLCtx).decls.toList.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``World.valid 1 do continue
    let saved ← saveState
    let found ← g.withContext do
      let pos ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``LT.lt #[← mkNumeral (mkConst ``Rat) 0, ← mkAppM ``World.own #[ty.getArg! 0, l]])
      if ← access pos.mvarId! 3 then
        let proof ← mkAppM ``World.held #[d.toExpr, pos]
        return some (← instantiateMVars proof, ← inferType proof)
      return none
    if let some (proof, fact) := found then
      g := (← g.note `held proof fact).2
      break
    saved.restore
  closes g (← `(tactic| (
    try go_mem_held
    simp only [GV.Mem.Slice.region, GV.Mem.Ref.region, GV.Mem.Ref.field_iff, GV.Mem.Slice.at, GV.Mem.Ref.at, GV.Mem.Ref.new_id,
      GV.Mem.Ref.new_nil, GV.Mem.Dict.new_nil, GV.Mem.Dict.new_id, GV.Mem.Dict.new_at, GV.Mem.noEntries_apply, GV.Mem.World.alloc_next, GV.Mem.World.write_next, GV.Mem.freshSlice_id,
      GV.Mem.freshSlice_offset, GV.Mem.subslice_id, GV.Mem.Dict.region_iff, GV.Mem.Dict.at] at *
    first | contradiction | omega | (simp only [Bool.false_eq_true, false_and, *] at *; done) | go_mem_arith)))

elab_rules : tactic
  | `(tactic| go_mem_outside) => do
    let g ← getMainGoal
    let rest := (← getGoals).tail
    let t ← g.withContext do instantiateMVars (← g.getType)
    let t := t.consumeMData.headBeta
    unless t.isAppOfArity ``Not 1 do throwError "go_mem_outside: not a negation"
    let s := (t.getArg! 0).consumeMData.headBeta
    if s.isConstOf ``False then g.assign (mkConst ``not_false); setGoals rest; return
    -- A position of the slice that the region belongs to: compare numbers.
    if s.isAppOfArity ``Slice.region 5 && s.appArg!.isAppOfArity ``Slice.at 3 && s.getArg! 1 == s.appArg!.getArg! 1 then
      if ← closes g (← `(tactic| (
          intro inside
          have inside := (GV.Mem.Slice.region_at_iff.mp inside).2
          first | omega | go_mem_arith))) then
        setGoals rest
        return
      throwError "go_mem_outside: the position may lie in the region"
    -- The location is the argument of a region, also below `∨`.
    let l? ← g.withContext do
      let some r := s.find? fun e => e.isAppOfArity ``Slice.region 5 || e.isAppOfArity ``Ref.region 3 ||
        e.isAppOfArity ``Ref.field 4 || e.isAppOfArity ``Dict.region 4 | return none
      let l := r.appArg!
      return if l.hasLooseBVars then none else some l
    let some l := l? | throwError "go_mem_outside: no region"
    let saved ← saveState
    let (_, g') ← g.intro `inRegion
    if ← clash g' l 2 then setGoals rest
    else
      saved.restore
      throwError "go_mem_outside: the location may lie in the region"

/-! ### Values -/

-- The premises of an instantiated fact that are still open.
def openArgs (xs : Array Lean.Expr) : MetaM (List MVarId) :=
  xs.toList.filterMapM fun x => do
    if ← x.mvarId!.isAssigned then return none else return some x.mvarId!

-- State the equations between words in the context for their signed values,
-- and the range of each word that the goal or a hypothesis uses.
elab "go_mem_ranges" : tactic => do
  let mut g ← getMainGoal
  let rest := (← getGoals).tail
  let equations ← g.withContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      for (h, ty) in ← conjuncts d.toExpr d.type do
        if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isAppOf ``BitVec then
          out := out.push (← mkCongrArg (← mkAppOptM ``BitVec.toInt #[(ty.getArg! 0).getArg! 0]) h)
    return out
  for h in equations do
    g := (← g.note `signed h (← g.withContext do inferType h)).2
  let words ← g.withContext do
    let out ← IO.mkRef (#[] : Array Lean.Expr)
    let visit := fun e : Lean.Expr => e.forEach fun t => do
      if t.isAppOfArity ``BitVec.toInt 2 then
        let x := t.getArg! 1
        unless x.hasLooseBVars || x.isAppOf ``HAdd.hAdd || x.isAppOf ``HSub.hSub ||
            x.isAppOf ``OfNat.ofNat || (← out.get).contains x do
          out.modify (·.push x)
      else if t.isAppOfArity ``HAdd.hAdd 6 || t.isAppOfArity ``HSub.hSub 6 then
        if (t.getArg! 0).isAppOf ``BitVec then
          for x in [t.getArg! 4, t.getArg! 5] do
            unless x.hasLooseBVars || (← out.get).contains x do out.modify (·.push x)
    visit (← instantiateMVars (← g.getType))
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then visit (← instantiateMVars d.type)
    out.get
  for x in words do
    let facts ← g.withContext do
      return #[← mkAppOptM ``BitVec.toInt_lt #[none, some x], ← mkAppOptM ``BitVec.le_toInt #[none, some x]]
    for f in facts do
      g := (← g.note `range f (← g.withContext do inferType f)).2
  setGoals (g :: rest)

-- Signed arithmetic on words that do not wrap around, such as `n - i` for
-- a counter `i` below `n`.
macro "go_mem_signed" : tactic => `(tactic| (
  try apply BitVec.eq_of_toInt_eq
  go_mem_ranges
  try simp (disch := omega) only [BitVec.toInt_add, BitVec.toInt_sub, BitVec.reduceToInt, GV.signed_word,
    Int.bmod_eq_of_le, Int.sub_zero, Int.add_zero] at *
  first | done | omega))

-- Equations between words that hold with wrapping, such as
-- `x * 2 = x + x`, through their values as naturals.
macro "go_mem_wrap" : tactic => `(tactic| (
  try simp only [GV.word]
  first | rfl | bv_omega))

-- Order of unsigned values, such as `i + 1 <= 256` for a uint16 below 256.
macro "go_mem_unsigned" : tactic => `(tactic| bv_omega)

-- Equal conditions, such as `x < 128` and `x <= 127`.
macro "go_mem_bool" : tactic => `(tactic| (
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
  first | done | go_mem_arith))

-- Hypotheses `s.offset = 0`, as for a new slice, as rewrite rules.
def offsetRules (g : MVarId) : MetaM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := g.withContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``Slice.offset 2 && (ty.getArg! 2).nat?.isSome then
      out := out.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent d.userName):ident))
  return out

-- Read written and allocated worlds at known locations.
elab "go_mem_heap" loc:(Parser.Tactic.location)? : tactic => do
  let rules ← offsetRules (← getMainGoal)
  evalTactic (← `(tactic|
    simp (disch := omega) only [GV.Mem.World.write_heap, GV.Mem.World.alloc_heap,
    GV.Mem.World.write_next, GV.Mem.World.alloc_next, GV.Mem.World.write_own,
    GV.Mem.World.write_full, GV.Mem.World.alloc_own, GV.Mem.World.alloc_full, GV.Mem.one_pos,
    GV.Mem.World.hold_heap, GV.Mem.World.hold_own, GV.Mem.World.hold_next,
    GV.Mem.Slice.at_eq_at, GV.Mem.Ref.at_eq_at, GV.Mem.Slice.at_ne_at, GV.Mem.Slice.at_ne_ref,
    GV.Mem.Ref.at_ne_slice, GV.Mem.Slice.pair_ne_at, GV.Mem.Slice.at_ne_pair, GV.Mem.Ref.at_eq_iff, GV.Mem.Ref.pair_eq_at, GV.Mem.Ref.at_eq_pair,
    GV.Mem.Slice.at_fst, GV.Mem.Slice.at_snd, GV.Mem.zeros_apply, GV.Mem.listed_apply, GV.Mem.copied_apply,
    GV.Mem.Ref.at_fst, GV.Mem.Ref.new_at, GV.Mem.Ref.new_id, GV.Mem.Dict.new_at, GV.Mem.Dict.new_id, GV.Mem.noEntries_apply, GV.Mem.Mem.dec_enc,
    GV.Mem.cells_apply, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq, eq_self,
    and_self, and_true, true_and, and_false, false_and, ite_true, ite_false, ↓reduceIte,
    Nat.reduceEqDiff, Nat.zero_add, if_neg, if_pos, BitVec.reduceAdd, $rules,*] $[$loc]?))

-- Rewrite the left side of an equation goal `a = b` with an equation from
-- the context, instantiated at the goal's positions, until it closes.
partial def chain (g : MVarId) (facts : Array (Lean.Expr × Lean.Expr)) (fuel : Nat) :
    TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Eq 3 do return false
  -- An equation that states the goal.
  for (p, ty) in facts do
    let saved ← saveState
    try
      let (xs, _, body) ← forallMetaTelescopeReducing ty
      let body := body.consumeMData
      if body.isAppOfArity ``Eq 3 && t.isAppOfArity ``Eq 3 then
       if ← isDefEq body t then
         g.assign (mkAppN p xs)
         if ← premises (← openArgs xs) then return true
    catch _ => pure ()
    saved.restore
  -- After a step, the value may be one that a store or an allocation wrote.
  if ← closes g (← `(tactic| (go_mem_heap; first | done | with_reducible rfl))) then return true
  if fuel == 0 then return false
  -- A step from the goal's left side.
  for (p, ty) in facts do
    let saved ← saveState
    try
      let (xs, _, body) ← forallMetaTelescopeReducing ty
      let body := body.consumeMData
      if body.isAppOfArity ``Eq 3 then
       if ← isDefEq (body.getArg! 1) (t.getArg! 1) then
         let rest ← mkFreshExprMVar (← mkEq (body.getArg! 2) (t.getArg! 2))
         g.assign (← mkEqTrans (mkAppN p xs) rest)
         if ← premises (← openArgs xs) then
           if ← chain rest.mvarId! facts (fuel - 1) then return true
    catch _ => pure ()
    saved.restore
  return false

elab "go_mem_value" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let saved ← saveState
  -- Stores first: a read after a write of the same position is the value.
  setGoals [g]
  evalTactic (← `(tactic| try subst_vars))
  evalTactic (← `(tactic| try go_mem_held))
  evalTactic (← `(tactic| try go_mem_heap))
  if (← getGoals).isEmpty then setGoals rest; return
  let g ← getMainGoal
  if ← closes g (← `(tactic| first | rfl | with_reducible assumption)) then setGoals rest; return
  let facts ← g.withContext do
    let mut out := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then out := out ++ (← conjuncts d.toExpr d.type)
    -- Each frame keeps the values outside its region, read in either world.
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless (← instantiateMVars d.type).isAppOfArity ``Frame 4 do continue
      for lemma in [``Frame.dec_held, ``Frame.dec_held_symm] do
        let p ← mkAppM lemma #[d.toExpr]
        out := out.push (p, ← inferType p)
    pure out
  if ← chain g facts 3 then
    setGoals rest
  else
    saved.restore
    throwError "go_mem_value: no chain of equations"


-- A part of a value, such as an array element, after stores to the location
-- or to another part.
macro "go_mem_parts" : tactic => `(tactic| (
  try subst_vars
  try go_mem_held
  try go_mem_heap
  simp (disch := omega) only [GV.Mem.Mem.dec_enc, GV.Mem.Arr.getD_set, GV.Mem.Arr.getD_fill,
    GV.Mem.Ref.same_self, Bool.true_and, Bool.and_true, if_pos, if_neg, and_self, true_and, and_true]
  first
    | done
    | with_reducible rfl
    | go_mem_fact
    | go_mem_arith
    | (split <;> first | done | with_reducible rfl | go_mem_fact | go_mem_arith)))

-- Whether two arrays are equal, by their elements. For equal ones the position
-- stays a variable. Different ones have a position that shows it.
elab "go_mem_arrays" : tactic => do
  let rest := (← getGoals).tail
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let differ := t.isAppOfArity ``Not 1
    let some (ty, a, b) := (if differ then (t.getArg! 0).consumeMData else t).eq? | throwError "go_mem_arrays: no equation"
    unless ty.isAppOfArity ``Arr 2 do throwError "go_mem_arrays: no arrays"
    if !differ then
      if let some [] ← runOn g (← `(tactic| (with_reducible apply GV.Mem.Arr.ext; go_mem_fact))) then
        setGoals rest
        return
    -- The value of an element out of bounds, as the terms name it.
    let α := ty.getArg! 1
    let mut z? : Option Lean.Expr := none
    let mut context := #[t]
    for d in ← getLCtx do unless d.isImplementationDetail do context := context.push (← instantiateMVars d.type)
    for u in context do
      if z?.isSome then break
      z? := (u.find? fun e => !e.hasLooseBVars && ((e.isAppOfArity ``Arr.fill 3 && e.getArg! 0 == α) ||
        (e.isAppOfArity ``List.getD 4 && e.getArg! 0 == α))).map (·.appArg!)
    let z ← match z? with
      | some z => pure z
      | none => mkAppOptM ``Inhabited.default #[α, none]
    let same ← mkAppOptM ``Arr.eq_iff #[none, none, z, a, b]
    let elements ← `(tactic| (
      simp (disch := omega) only [GV.Mem.Arr.getD_set, GV.Mem.Arr.getD_fill, Bool.true_and, Bool.and_true, if_pos, if_neg, and_self, true_and, and_true]
      try (repeat' split)
      all_goals first | done | rfl | (exfalso; omega) | go_mem_decide | go_mem_fact | go_mem_arith))
    if differ then
      let (h, g) ← g.intro `same
      let (h, g) ← g.withContext do g.note `each (← mkAppM ``Iff.mp #[same, .fvar h])
      let some n := (← whnf (ty.getArg! 0)).nat? <|> (← whnf (ty.getArg! 0)).rawNatLit? | throwError "go_mem_arrays: unknown length"
      for i in [0:min n 16] do
        let saved ← saveState
        let done ← g.withContext do
          let i := mkNatLit i
          let lt ← mkDecideProof (← mkAppM ``LT.lt #[i, ty.getArg! 0])
          let here := mkApp2 (.fvar h) i lt
          let no ← mkFreshExprSyntheticOpaqueMVar (mkNot (← instantiateMVars (← inferType here)).headBeta)
          unless ← closes no.mvarId! elements do return false
          g.assign (← mkFalseElim (← g.getType) (mkApp no here))
          return true
        if done then
          setGoals rest
          return
        saved.restore
      throwError "go_mem_arrays: no position shows a difference"
    let gs ← g.apply (← mkAppM ``Iff.mpr #[same])
    setGoals gs
    evalTactic (← `(tactic| (intro i below; $elements)))
    unless (← getGoals).isEmpty do throwError "go_mem_arrays: an element stays open"
    setGoals rest

-- An interface value whose dynamic type a test or an assertion has shown.
macro "go_mem_dynamic" : tactic => `(tactic| (
  simp only [GV.Mem.Iface.is_iff] at *
  repeat
    obtain ⟨_, h⟩ := ‹∃ _, _ = some (_, _)›
    subst h
  simp [GV.Mem.Iface.of]))

-- A known content as a rewrite rule from the stored value.
theorem literal_dec {n k : Nat} {v : Val} :
    (BitVec.ofNat n k = Mem.dec v) = (Mem.dec v = BitVec.ofNat n k) :=
  propext eq_comm

-- Discharge a side condition of `Frame.heap_outside`: the object is old, or
-- the location belongs to none of the objects a call writes.
macro "go_mem_old" : tactic => `(tactic| (
  try simp only [GV.Mem.Ref.region, GV.Mem.Ref.at, GV.Mem.Ref.new_nil, GV.Mem.Dict.new_nil, GV.Mem.Dict.new_id, GV.Mem.Dict.new_at, GV.Mem.noEntries_apply, GV.Mem.Ref.new_id,
    GV.Mem.World.alloc_next, GV.Mem.World.write_next, not_false_eq_true, not_or, not_and,
    and_true, true_and, forall_const, true_implies]
  try omega
  first | done | go_mem_outside))

-- Read the locations of known objects before the calls that keep them.
elab "go_mem_frames" loc:(Parser.Tactic.location)? : tactic => do
  let g ← getMainGoal
  let frames ← g.withContext do
    (← getLCtx).decls.toList.reverse.filterMapM fun
      | some d => do
        let ty ← instantiateMVars d.type
        return if !d.isImplementationDetail && ty.isAppOfArity ``Frame 4 then some d.fvarId else none
      | none => return none
  for f in frames do
    let some g ← (do try return some (← getMainGoal) catch _ => return none) | return
    let known ← g.withContext do return (← getLCtx).contains f
    if known then
      let h ← g.withContext do Term.exprToSyntax (.fvar f)
      evalTactic (← `(tactic| try simp (disch := go_mem_old) only
        [GV.Mem.Frame.heap_outside $h, GV.Mem.Frame.own_outside $h] $[$loc]?))

-- A value or a permission read through a pointer after stores and
-- allocations. Two pointers may name the same object: split on which store
-- wrote the location, as far as the order of identities leaves it open.
macro "go_mem_alias" : tactic => `(tactic| (
  try subst_vars
  try go_mem_held
  try simp only [GV.Mem.Ref.new_at, GV.Mem.Ref.new_id, GV.Mem.Ref.new_nil, GV.Mem.Dict.new_nil, GV.Mem.Dict.new_id, GV.Mem.Dict.new_at, GV.Mem.noEntries_apply,
    GV.Mem.World.alloc_next, GV.Mem.World.write_next] at *
  go_mem_frames
  try go_mem_heap
  first
    | done
    | with_reducible rfl
    -- A branch on a call's result that its contract excludes.
    | contradiction
    | (repeat' split
       all_goals try simp only [GV.Mem.Mem.dec_enc]
       all_goals first
         | done
         | with_reducible rfl
         | with_reducible assumption
         | omega
         | (exfalso; omega)
         | go_mem_value
         -- Equal identities name equal locations.
         | (simp only [GV.Mem.Ref.at, *]; done)
         | (simp only [GV.Mem.Mem.dec_enc, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, *]; done)
         | go_mem_access
         | (go_mem_frames at *
            try go_mem_heap at *
            try simp only [GV.Mem.Close.literal_dec] at *
            try simp only [GV.Mem.Mem.dec_enc, GV.Mem.one_pos, Bool.false_eq, Bool.true_eq,
              decide_eq_false_iff_not, decide_eq_true_eq, BitVec.reduceAdd, BitVec.reduceSub,
              BitVec.reduceMul, true_and, and_true, and_self, *]
            first
              | done
              | contradiction
              | omega
              | go_mem_signed
              -- Equations between two contents give the values of one another.
              | (simp only [*] at *
                 try simp only [GV.Mem.Close.literal_dec] at *
                 simp only [BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, *]
                 done)))))

-- Arithmetic after instantiating each bounded fact `∀ i, i < n → P i`,
-- also inside a conjunction, at the positions the goal reads where `omega`
-- shows the bound.
elab "go_mem_bounded" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let saved ← saveState
  let g ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let indices := (GV.Mem.Tactics.slicePositions target #[]).map (·.getArg! 2)
    if indices.isEmpty then throwError "go_mem_bounded: no positions in the target"
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      for (q, ty) in ← factClose.conjunctsOf d.toExpr d.type do
        let .forallE _ dom body _ := ty | continue
        unless dom.consumeMData.isConstOf ``Nat do continue
        for k in indices do
          let .forallE _ premise concl _ := body.instantiate1 k | continue
          if premise.hasLooseBVars || concl.hasLooseBVars then continue
          let bound ← mkFreshExprMVar premise
          let closed ← try
              let r ← Lean.Elab.Tactic.run bound.mvarId! (evalTactic (← `(tactic| go_mem_arith)))
              pure r.isEmpty
            catch _ => pure false
          unless closed do continue
          let (_, g') ← g.note `inst (mkApp2 q k bound) concl
          g := g'
    pure g
  setGoals [g]
  try
    evalTactic (← `(tactic| omega))
    setGoals rest
  catch _ =>
    saved.restore
    throwError "go_mem_bounded: omega fails"

/-! ### Values across frames -/

-- A value of an earlier world read where a frame from it to a later world
-- keeps it: read it in the later world, then close the goal there.
elab "go_mem_unframe" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let frames ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun
      | some d => do
        let ty ← instantiateMVars d.type
        return if ty.isAppOfArity ``Frame 4 then some d.userName else none
      | none => return none
  for f in frames do
    let saved ← saveState
    setGoals [g]
    try
      let fi := mkIdent f
      evalTactic (← `(tactic| (
        rw [← GV.Mem.Frame.heap_held $fi:ident]
        -- The value, then that the position had a share and lies outside
        -- the region.
        first | go_mem_fact | go_mem_value | go_mem_arith
        all_goals first
          | with_reducible assumption
          | go_mem_access
          | go_mem_outside)))
      if (← getGoals).isEmpty then setGoals rest; return
    catch _ => pure ()
    saved.restore
  throwError "go_mem_unframe: no frame keeps this value"

-- The closed positions `s.at e` a predicate `fun i => …` reads.
def collectPositions (p : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let .lam _ _ b _ := p | return #[]
  let mut out : Array Lean.Expr := #[]
  for e in subterms b do
    -- An element of a slice or a byte of a string.
    let i := if e.isAppOfArity ``Slice.at 3 || e.isAppOfArity ``List.getD 4 then some (e.getArg! 2) else none
    if let some i := i then
      unless i.hasLooseBVars || out.contains i do out := out.push i
  return out
where
  subterms (e : Lean.Expr) : Array Lean.Expr :=
    let here := #[e]
    match e with
    | .app f a => here ++ subterms f ++ subterms a
    | .lam _ t b _ | .forallE _ t b _ => here ++ subterms t ++ subterms b
    | .mdata _ b => subterms b
    | .letE _ t v b _ => here ++ subterms t ++ subterms v ++ subterms b
    | .proj _ _ b => here ++ subterms b
    | _ => here

-- Read each value of the target in the earliest world whose frames keep it.
partial def reframe (g : MVarId) (fuel : Nat) : TacticM MVarId := g.withContext do
  if fuel == 0 then return g
  let t ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Frame 4 do continue
    let mut locs : Array Lean.Expr := #[]
    for e in collectPositions.subterms t do
      if e.isAppOfArity ``World.heap 2 && !e.hasLooseBVars && e.getArg! 0 == ty.getArg! 3 then
        unless locs.contains (e.getArg! 1) do locs := locs.push (e.getArg! 1)
    for l in locs do
      let saved ← saveState
      try
        let p ← mkAppOptM ``Frame.heap_held #[none, none, none, none, some d.toExpr, some l]
        let (xs, _, _) ← forallMetaTelescopeReducing (← inferType p)
        if ← premises (xs.toList.map (·.mvarId!)) then
          let r ← g.rewrite t (← instantiateMVars (mkAppN p xs)) (config := { transparency := .reducible })
          return ← reframe (← g.replaceTargetEq r.eNew r.eqProof) (fuel - 1)
      catch _ => pure ()
      saved.restore
  return g

elab "go_mem_reframe" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let g' ← reframe g 24
  if g' == g then throwError "go_mem_reframe: no frame keeps a value of the target"
  setGoals (g' :: rest)

-- A region that names the object of the location `p.at i` contains it, so no
-- proof can show that the location lies outside.
def names (region l : Lean.Expr) : Bool :=
  l.isAppOfArity ``Ref.at 3 && go (region.beta #[l]) (l.getArg! 1)
where
  go (t p : Lean.Expr) : Bool :=
    match t with
    | .mdata _ t => go t p
    | .app (.app (.const ``Or _) a) b => go a p || go b p
    | _ => t.isAppOfArity ``Ref.region 3 && t.getArg! 1 == p

-- Rewrite the goal and every other hypothesis with the equation `h`. The
-- result is `none` if that closes the goal. Fail if nothing changes.
def rewriteAll (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := g.withContext do
  let rules ← ({} : SimpTheorems).add (.fvar h) #[] (.fvar h)
  let ctx ← Simp.mkContext (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  let others := (← g.getNondepPropHyps).filter (· != h)
  let (r, _) ← simpGoal g ctx (fvarIdsToSimp := others)
  return r.map (·.2)

-- State every value that the goal and the hypotheses read in the earliest
-- world that has it: calls and loops keep what they may not write. Then two
-- descriptions of a region, such as the elements of a field before and
-- after a loop, are the same.
partial def rebase (g : MVarId) (fuel : Nat) (changed := false) (failed : Lean.ExprSet := {}) :
    TacticM (MVarId × Bool × Lean.ExprSet) := g.withContext do
  if fuel == 0 then return (g, changed, failed)
  let mut failed := failed
  let mut frames := #[]
  -- Every value that is read, once.
  let reads ← IO.mkRef (#[] : Array Lean.Expr)
  let collect (t : Lean.Expr) : MetaM Unit := t.forEach fun e => do
    if (e.isAppOfArity ``World.heap 2 || e.isAppOfArity ``Dict.entries 6) && !e.hasLooseBVars &&
        !(← reads.get).contains e then
      reads.modify (·.push e)
  collect (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Frame 4 then frames := frames.push (d.toExpr, ty)
    if ← isProp ty then collect ty
  for (h, ty) in frames do
    for read in ← reads.get do
      let entries := read.isAppOfArity ``Dict.entries 6
      unless read.getArg! (if entries then 4 else 0) == ty.getArg! 3 do continue
      let l ← if entries then mkAppM ``Dict.at #[read.getArg! 5] else pure (read.getArg! 1)
      -- Do not try a location again that this frame may have changed.
      let key := mkApp ty l
      if failed.contains key || names (ty.getArg! 0) l then continue
      if (← lostValues.get).1.contains key.hash then
        lostValues.modify fun (known, _) => (known, true)
        continue
      -- A location that is itself read in the later world: settle that first.
      if (l.find? (· == ty.getArg! 3)).isSome then continue
      let saved ← saveState
      try
        let p ← mkAppOptM ``Frame.heap_held #[none, none, none, none, some h, some l]
        let (xs, _, _) ← forallMetaTelescopeReducing (← inferType p)
        if ← premises (xs.toList.map (·.mvarId!)) then
          let eq ← instantiateMVars (mkAppN p xs)
          let eq ← if entries then mkAppOptM ``Dict.entries_kept #[none, none, none, none, none, none, some (read.getArg! 5), some eq] else pure eq
          let (e, g') ← g.note `kept_value eq
          if let some g'' ← rewriteAll g' e then
            return ← rebase (← g''.tryClear e) (fuel - 1) true failed
      catch _ => pure ()
      saved.restore
      failed := failed.insert key
      lostValues.modify fun (known, skipped) => (known.insert key.hash, skipped)
  return (g, changed, failed)

-- Split the conjunctions of the context into single facts, once each, and
-- drop that a call gave a share back: its frame says so too.
def flattenFacts (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let ands ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun
      | some d => do
        if d.isImplementationDetail then return none
        return if (← instantiateMVars d.type).consumeMData.isAppOfArity ``And 2 then some d.fvarId else none
      | none => return none
  let mut seen : Lean.ExprSet := ← g.withContext do
    let mut out := {}
    for d in ← getLCtx do
      unless d.isImplementationDetail do out := out.insert (← instantiateMVars d.type)
    return out
  for h in ands do
    let (name, parts) ← g.withContext do return (← h.getUserName, ← conjuncts (.fvar h) (← h.getType))
    for (p, ty) in parts do
      if seen.contains ty then continue
      if (permission? ty).any fun (_, w, _) => w.isNone then continue
      seen := seen.insert ty
      g := (← g.note name p ty).2
    g ← g.tryClear h
  return g

-- The positions of slices that a fact names.
def closedPositions (t : Lean.Expr) : Array Lean.Expr := Id.run do
  let mut out := #[]
  for e in collectPositions.subterms t do
    if e.isAppOfArity ``Slice.at 3 && !e.hasLooseBVars && !out.contains (e.getArg! 2) then
      out := out.push (e.getArg! 2)
  return out

-- Two names of one position, such as `i` and `n - 1` once `i` is known to be
-- the last one: use one of them everywhere.
elab "go_mem_positions" : tactic => do
  let rest := (← getGoals).tail
  let mut g ← getMainGoal
  let positions ← g.withContext do
    let mut out := closedPositions (← instantiateMVars (← g.getType))
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then
          for i in closedPositions (← instantiateMVars d.type) do
            unless out.contains i do out := out.push i
    return out
  if positions.size > 8 then throwError "go_mem_positions: too many positions"
  let mut changed := false
  let mut gone : Array Lean.Expr := #[]
  for i in positions do
    for j in positions do
      if i == j || gone.contains i || gone.contains j || (i.nat?.isSome && j.nat?.isSome) then continue
      -- Keep the first one, and never replace a literal.
      if positions.idxOf j < positions.idxOf i || j.nat?.isSome then continue
      let saved ← saveState
      let eq ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← mkEq j i)
      if ← closes eq.mvarId! (← `(tactic| go_mem_arith)) then
        let (e, g') ← g.note `same_position (← instantiateMVars eq)
        if let some (some g'') ← observing? (rewriteAll g' e) then
          g ← g''.tryClear e
          changed := true
          gone := gone.push j
          continue
      saved.restore
  unless changed do throwError "go_mem_positions: no two positions are the same"
  setGoals (g :: rest)

-- A value in memory or one of its fields, or the length of a slice.
def isRead : Lean.Expr → Bool
  | .mdata _ e => isRead e
  | .app f a =>
    let e := Lean.Expr.app f a
    if e.isAppOfArity ``Slice.size 2 then !e.hasLooseBVars
    else if e.isAppOfArity ``Mem.dec 3 then !e.hasLooseBVars && a.isAppOfArity ``World.heap 2
    else (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && isRead a
  | _ => false

-- Rewrite with the facts `x = e` about a value `x` read from memory, unless
-- `e` mentions `x`. Return the facts used so far, and no goal if the facts
-- contradict each other.
def useValues (g : MVarId) (used : Array Lean.Expr) : TacticM (Option MVarId × Array Lean.Expr) := do
  let mut g := g
  let mut used := used
  let facts ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun
      | some d => do
        if d.isImplementationDetail then return none
        let ty ← instantiateMVars d.type
        return if ty.isAppOfArity ``Eq 3 && isRead (ty.getArg! 1) then some ty else none
      | none => return none
  for ty in facts do
    let (x, e) := (ty.getArg! 1, ty.getArg! 2)
    if used.contains x || (e.find? (· == x)).isSome then continue
    used := used.push x
    -- An earlier rewriting can have changed the hypothesis.
    let some h ← g.withContext do
      (← getLCtx).findDeclM? fun d => return if (← instantiateMVars d.type) == ty then some d.fvarId else none
      | continue
    match ← observing? (rewriteAll g h) with
    | some (some g') => g := g'
    | some none => return (none, used)
    | none => pure ()
  return (some g, used)

elab "go_mem_rebase" : tactic => do
  let rest := (← getGoals).tail
  let mut g ← substWorlds (← getMainGoal)
  let mut held := false
  let mut used : Array Lean.Expr := #[]
  let mut failed : Lean.ExprSet := {}
  for _ in [0:8] do
    -- Stores at other locations, then calls and loops.
    for tac in [← `(tactic| go_mem_words at *), ← `(tactic| go_mem_heap at *), ← `(tactic| simp only [and_not_self_iff] at *)] do
      match ← runOn g tac with
      | some [g'] => g := g'
      | some _ => setGoals rest; return
      | none => pure ()
    let (g', changed, failed') ← rebase g 24 false failed
    failed := failed'
    g ← flattenFacts g'
    if changed then continue
    -- Values that a call states in terms of others, as `p.n == old(p.n) + 1`.
    let (g'?, stated) ← useValues g used
    let some g' := g'? | setGoals rest; return
    g := g'
    if stated.size > used.size then
      used := stated
      continue
    -- A store whose location is still compared with others: state which
    -- objects existed before it.
    let undecided ← g.withContext do
      let unclear (t : Lean.Expr) := (t.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
        (e.getArg! 1).isAppOfArity ``Eq 3).isSome
      if unclear (← instantiateMVars (← g.getType)) then pure true else
        (← getLCtx).anyM fun d => return !d.isImplementationDetail && unclear (← instantiateMVars d.type)
    unless undecided && !held do break
    held := true
    if let some [g'] ← runOn g (← `(tactic| go_mem_held)) then g := g'
    failed := {}
  setGoals (g :: rest)

/-! ### Branch conditions -/

-- A closed proposition that evaluates to true.
def decided (p : Lean.Expr) : MetaM Lean.Expr := do
  let d ← mkDecide p
  unless (← withAtLeastTransparency .default (whnf d)).isConstOf ``Bool.true do throwError "decided: not true"
  mkDecideProof p

-- A comparison `a = b` or `(a == b) = false`: whether it is positive, and
-- its sides. Heap values are left to the frame steps.
def comparison? (ty : Lean.Expr) : Option (Bool × Lean.Expr × Lean.Expr) := do
  if ty.isAppOfArity ``Not 1 then
    let eq := (ty.getArg! 0).consumeMData
    guard (eq.isAppOfArity ``Eq 3 && (eq.find? (·.isConstOf ``World)).isNone)
    return (false, (eq.getArg! 1).consumeMData, (eq.getArg! 2).consumeMData)
  guard (ty.isAppOfArity ``Eq 3 && (ty.find? (·.isConstOf ``World)).isNone)
  let (a, b) := ((ty.getArg! 1).consumeMData, (ty.getArg! 2).consumeMData)
  if a.isAppOfArity ``BEq.beq 4 && b.isConstOf ``Bool.false then
    return (false, a.getArg! 2, a.getArg! 3)
  return (true, a, b)

theorem beq_conflict [BEq α] [LawfulBEq α] {a b : α} (h : a = b) (no : (a == b) = false) : False :=
  beq_eq_false_iff_ne.mp no h

-- A proof of `False` from two comparisons of the same value.
def conflict? (p tp q tq : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (pos, a, b) := comparison? tp | return none
  let some (pos', a', b') := comparison? tq | return none
  unless a == a' do return none
  -- An equation against a comparison that failed, in either form.
  let differ := fun (eq no ty : Lean.Expr) =>
    if ty.isAppOfArity ``Not 1 then mkAppM' no #[eq] else mkAppM ``beq_conflict #[eq, no]
  try
    match pos, pos' with
    | true, false => if b == b' then return some (← differ p q tq)
    | false, true => if b == b' then return some (← differ q p tp)
    | true, true =>
      -- Two different literals.
      if b == b' || b.hasFVar || b'.hasFVar then return none
      let ne ← decided (mkNot (← mkEq b b'))
      return some (mkApp ne (← mkEqTrans (← mkEqSymm p) q))
    | false, false => pure ()
  catch _ => pure ()
  return none

-- Use the branch conditions: close a goal under two contradictory ones, and
-- state the other side of a disjunction when they rule one side out.
elab "go_mem_branches" : tactic => do
  let rest := (← getGoals).tail
  let mut g ← getMainGoal
  let facts (g : MVarId) : MetaM (Array (Lean.Expr × Lean.Expr)) := g.withContext do
    let mut out := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then out := out ++ (← conjuncts d.toExpr d.type)
    return out
  let refuted (g : MVarId) (side : Lean.Expr) (conds : Array (Lean.Expr × Lean.Expr)) :
      MetaM (Option Lean.Expr) := g.withContext do
    -- A side `true = false`, after a condition was substituted.
    if side.isAppOfArity ``Eq 3 && !side.hasFVar && !side.hasMVar then
      if let some no ← observing? (decided (mkNot side)) then return some no
    withLocalDeclD `side side fun h => do
      for (p, ty) in conds do
        if let some no ← conflict? h side p ty then return some (← mkLambdaFVars #[h] no)
      return none
  -- State a fact as it is and in the normal form of the target.
  let state (g : MVarId) (p ty : Lean.Expr) : TacticM MVarId := do
    let g := (← g.note `resolved p ty).2
    let normal := (← g.note `resolved_normal p ty).2
    let saved ← saveState
    if let some [g'] ← runOn normal
        (← `(tactic| go_mem_words at $(mkIdent `resolved_normal):ident)) then
      return g'
    saved.restore
    return normal
  let mut known : Array Lean.Expr := #[]
  for _ in [0:3] do
    let all ← facts g
    let conds := all.filter fun (_, ty) => (comparison? ty).isSome
    let mut changed := false
    for (p, ty) in all do
      if ty.isAppOfArity ``Or 2 && !known.contains ty then
        let (a, b) := (ty.getArg! 0, ty.getArg! 1)
        if let some no ← refuted g a conds then
          let pr ← g.withContext do mkAppM ``Or.resolve_left #[p, no]
          g ← state g pr b
        else if let some no ← refuted g b conds then
          let pr ← g.withContext do mkAppM ``Or.resolve_right #[p, no]
          g ← state g pr a
        else continue
        known := known.push ty
        changed := true
      else if (comparison? ty).isSome then
        if let some no ← refuted g ty conds then
          g.withContext do g.assign (← mkFalseElim (← g.getType) (mkApp no p))
          setGoals rest
          return
    unless changed do break
  if known.isEmpty then throwError "go_mem_branches: the conditions decide nothing"
  setGoals (g :: rest)

-- Compare allocation identities: calls, stores and allocations only add
-- objects.
macro "go_mem_order" : tactic => `(tactic| (
  try subst_vars
  go_mem_held
  try simp only [GV.Mem.Ref.new_id, GV.Mem.Dict.new_id, GV.Mem.World.alloc_next, GV.Mem.World.write_next] at *
  go_mem_arith))

/-! ### Owned values -/

def ownedArity (c : Name) : MetaM Nat := return (← getConstInfo c).type.getForallBinderNames.length

-- The world whose heap a term of `ownedTerms` reads.
def worldOf (t : Lean.Expr) : Option Lean.Expr :=
  let h := if t.isAppOfArity ``World.heap 2 then t.appFn! else t.getArg! 0
  if h.isAppOfArity ``World.heap 1 then some h.appArg! else none

-- The same term about the world `w`.
def inWorld (t w : Lean.Expr) : Lean.Expr :=
  if t.isAppOfArity ``World.heap 2 then mkApp2 t.getAppFn w t.appArg!
  else mkAppN t.getAppFn (t.getAppArgs.set! 0 (mkApp (mkConst ``World.heap) w))

-- The worlds that a store, an allocation or a call turned into `w`.
partial def before (w : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let source (e : Lean.Expr) : Option Lean.Expr :=
    if e.isAppOfArity ``World.write 3 || e.isAppOfArity ``World.alloc 2 then some (e.getArg! 0) else none
  if let some x := source w then return #[x]
  let mut out := #[]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && t.getArg! 2 == w then
      if let some x := source (t.getArg! 1) then return #[x]
    if t.isAppOfArity ``Frame 4 && t.getArg! 3 == w && t.getArg! 2 != w then out := out.push (t.getArg! 2)
  -- Frames from the entry say less than the one of the last step.
  if out.size > 1 then
    let first := (← getLCtx).decls.toList.filterMap id |>.map (·.toExpr)
    let at? (x : Lean.Expr) := first.idxOf x
    out := out.qsort fun a b => at? a > at? b
  return out.extract 0 1

-- The pointer that a term of `ownedTerms` starts from.
def pointerOf (t : Lean.Expr) : Option Lean.Expr :=
  if t.isAppOfArity ``World.heap 2 then
    if t.appArg!.isAppOfArity ``Ref.at 3 then some (t.appArg!.getArg! 1) else none
  else none

-- The world before a call that only read, if the last step to `w` was one.
def unchanged (w : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some x := (← before w)[0]? | return none
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Frame 4 && t.getArg! 3 == w && t.getArg! 2 == x then
      if let .lam _ _ body _ := t.getArg! 0 then
        if body.isConstOf ``False then return some x
  return none

-- The owned values, and the reads `w.heap l`, that a goal mentions.
def ownedTerms (g : MVarId) : MetaM (Array Lean.Expr) := g.withContext do
  let owned := Vcs.ownedExt.getState (← getEnv)
  let found ← IO.mkRef (#[] : Array Lean.Expr)
  let visit (e : Lean.Expr) : MetaM Unit := do
    let e ← instantiateMVars e
    unless (e.find? fun t => t.isConst && owned.contains t.constName!).isSome do return
    e.forEach fun t => do
      if t.hasLooseBVars then return
      let c := t.getAppFn
      let hit ← if t.isAppOfArity ``World.heap 2 then pure true
        else if c.isConst && owned.contains c.constName! then pure (t.getAppNumArgs == (← ownedArity c.constName!)) else pure false
      if hit then unless (← found.get).contains t do found.modify (·.push t)
  for d in ← getLCtx do unless d.isImplementationDetail do visit d.type
  visit (← g.getType)
  -- A condition after a call that only read can read a node of a structure
  -- without naming the structure.
  let nodes := (← found.get).flatMap fun t => if t.isAppOfArity ``World.heap 2 then #[] else t.getAppArgs
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let e ← instantiateMVars d.type
    if e.getAppFn.isConstOf ``Frame then continue
    e.forEach fun t => do
      if t.hasLooseBVars || !t.isAppOfArity ``World.heap 2 || !t.appArg!.isAppOfArity ``Ref.at 3 then return
      if nodes.contains (t.appArg!.getArg! 1) then
        if !(← found.get).contains t && (← unchanged (t.getArg! 0)).isSome then found.modify (·.push t)
  found.get

-- The steps from the nearest earlier world that the context describes `t`, or
-- the node it reads, in. The array starts with `w` and is empty if no world does.
def stepsBack (t w : Lean.Expr) (all : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let known (x : Lean.Expr) := match pointerOf t with
    | some p => all.any fun s => worldOf s == some x &&
        (s == inWorld t x || (!s.isAppOfArity ``World.heap 2 && s.getAppArgs.contains p))
    | none => all.contains (inWorld t x)
  -- A new object is described by its allocation.
  let known (x : Lean.Expr) := known x || (t.isAppOfArity ``World.heap 2 && x.isAppOfArity ``World.alloc 2 &&
    (t.appArg!.find? fun s => s.isAppOfArity ``Ref.new 2 && s.appArg! == mkApp (mkConst ``World.next) (x.getArg! 0)).isSome)
  let mut steps := #[w]
  for _ in [0:frameDepth] do
    let some x := (← before steps.back!)[0]? | return #[]
    steps := steps.push x
    if known x then return steps
  return #[]

-- Facts that no step about owned values uses.
def dropUnused (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.getAppFn.isConstOf ``Start || t.getAppFn.isConstOf ``Part || t.getAppFn.isConstOf ``Meets then
      g ← g.tryClear d.fvarId
  return g

def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← getGoals
  let state ← saveState
  try
    setGoals [g]
    withoutRecover <| evalTactic tac
    if (← getGoals).isEmpty then setGoals saved; return true
    state.restore; return false
  catch _ => state.restore; return false

-- Keep the hypotheses about the steps up to `w`. What came later doesn't matter for
-- a value in `w`, and another condition of the function can lack it.
def upTo (g : MVarId) (w : Lean.Expr) : MetaM MVarId := g.withContext do
  let ctx ← getLCtx
  -- An allocated world is a term over earlier variables.
  let last := (Lean.collectFVars {} (← instantiateMVars w)).fvarIds.foldl (fun n x => max n ((ctx.find? x).elim 0 (·.index))) 0
  let sources ← before w
  let mut g := g
  for d in ctx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let t ← instantiateMVars d.type
    -- The arguments of the function follow the world that it starts in.
    let late := (Lean.collectFVars {} t).fvarIds.any fun x => (ctx.find? x).elim false fun x =>
      x.index > last && x.type.isConstOf ``World
    let far := t.isAppOfArity ``Frame 4 && t.getArg! 3 == w && !sources.contains (t.getArg! 2)
    if late || far then g ← g.tryClear d.fvarId
  return g

-- Reuse a proof of `t` if all variables and hypotheses it needs are here.
def recallOwned (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (hyps, proof) := (← Vcs.ownedProofs.get)[t]? | trace[goverify.owned] "no entry of {(← Vcs.ownedProofs.get).size}"; return none
  let ctx ← getLCtx
  -- It can instantiate a fact with a variable that only another condition has.
  if (Lean.collectFVars {} proof).fvarIds.any (!ctx.contains ·) then return none
  let mut here : Std.HashMap Lean.Expr Lean.Expr := {}
  for d in ctx do
    unless d.isImplementationDetail do here := here.insert (← instantiateMVars d.type) d.toExpr
  let mut args := #[]
  for h in hyps do
    let some x := here[h]? | return none
    args := args.push x
  return some (← mkAuxTheorem t (mkAppN proof args).headBeta)

-- A search that is undone also takes the lemmas back that it split off.
partial def inlineLemmas (env : Environment) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const n us => match env.find? n with
      | some (.thmInfo i) => if n.isInternalDetail then some (inlineLemmas env (i.value.instantiateLevelParams i.levelParams us)) else none
      | _ => none
    | _ => none

def rememberOwned (t proof : Lean.Expr) : MetaM Unit := do
  let proof := inlineLemmas (← getEnv) proof
  let proof ← Core.betaReduce proof
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if proof.containsFVar d.fvarId && (← isProp d.type) then hyps := hyps.push d
  let types ← hyps.mapM fun d => instantiateMVars d.type
  if types.any (·.hasExprMVar) || proof.hasExprMVar then return
  let closed ← mkLambdaFVars (hyps.map (·.toExpr)) proof
  Vcs.ownedProofs.modify (·.insert t (types, closed))

-- Whether a step reads or writes the node of a pointer that `t` depends on. A
-- pointer that is only compared or passed on keeps its folded description.
def touched (g : MVarId) (t : Lean.Expr) : MetaM Bool := g.withContext do
  let ps ← t.getAppArgs.filterM fun a => return (← inferType a).getAppFn.isConstOf ``Ref
  if ps.any (·.isAppOf ``Ref.new) then return true
  let hit (e : Lean.Expr) := (e.find? fun s => s.isAppOfArity ``Ref.at 3 && ps.contains (s.getArg! 1)).isSome
  if hit (← instantiateMVars (← g.getType)) then return true
  (← getLCtx).anyM fun d => return !d.isImplementationDetail && hit (← instantiateMVars d.type)

-- Unfold an owned value `t` if the branch of its definition is known. Without
-- `wide`, a branch that mentions further owned values must also describe a node
-- that some step reads or writes.
def openOwned (g : MVarId) (t : Lean.Expr) (wide : Bool) : TacticM (Option MVarId) := g.withContext do
  let c := t.getAppFn.constName!
  let owned := Vcs.ownedExt.getState (← getEnv)
  for i in [1:20] do
    let rule := c ++ Name.mkSimple s!"path{i}"
    unless (← getEnv).contains rule do break
    let pf ← mkAppM rule t.getAppArgs
    let (hs, _, _) ← forallMetaTelescope (← inferType pf)
    let mut good := true
    for h in hs do
      if good && (← isProp (← inferType h)) then
        good ← closeWith h.mvarId! (← `(tactic| first | assumption | (simp only [Bool.not_eq_true]; assumption) | (simp [*]; done)))
    if good && !wide then
      let more := ((← instantiateMVars (← inferType (mkAppN pf hs))).find? fun s =>
        s.getAppFn.isConst && owned.contains s.getAppFn.constName! && s.getAppNumArgs == t.getAppNumArgs && s != t).isSome
      if more && !(← touched g t) then return none
    if good then return some (← g.note `unfolded (← instantiateMVars (mkAppN pf hs))).2
  return none

-- Close a condition about owned values once their parts are stated. Regions are
-- unions of parts, so this needs case splits and the framing rules of each
-- definition. It is the only step of the automation that searches, within
-- fixed limits. Everything else stays directed.
elab "go_mem_owned_close" : tactic => do
  let mut rules : Array (TSyntax ``Lean.Parser.Tactic.grindParam) := #[]
  for d in Vcs.ownedExt.getState (← getEnv) do
    for s in ["write", "alloc", "moved", "same"] do
      rules := rules.push (← `(Lean.Parser.Tactic.grindParam| $(mkIdent (d ++ Name.mkSimple s)):ident))
  evalTactic (← `(tactic| grind (splits := 25) (ematch := 12) [World.full_pos, = Owned.at_eq, = Owned.at_id, = Owned.region_id, = Owned.heap_write, = Owned.own_write, = Owned.next_write, = Owned.full_iff,
    = Owned.heap_alloc, = Owned.own_alloc, = Owned.next_alloc, = Mem.dec_enc, = Owned.new_id, = Owned.new_nil, = Owned.full_write, = Owned.write_valid, Owned.alloc_valid, Owned.frame_own, Owned.frame_heap, Owned.frame_next, $rules,*]))

-- Rewrite the goal and the hypotheses about owned values with `e : a = b`.
def rewriteOwned (g : MVarId) (e : FVarId) : TacticM MVarId := g.withContext do
  let some (_, a, _) := (← e.getType).eq? | return g
  let mut g := g
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == e then continue
    if ((← instantiateMVars d.type).find? (· == a)).isSome then hs := hs.push d.fvarId
  let thms ← (← ({} : SimpTheorems).add (.fvar e) #[] (.fvar e)).addConst ``Mem.dec_enc
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  try
    let (some (_, g'), _) ← simpGoal g ctx (fvarIdsToSimp := hs) | return g
    return g'
  catch _ => return g

def aboutValues (t : Lean.Expr) : Bool := (t.find? (·.isAppOf ``Owned.val)).isSome

def aboutOwners (t : Lean.Expr) : Bool :=
  -- that a cell or a whole structure is unchanged
  let unchanged := t.isAppOfArity ``Eq 3 &&
    ((t.getArg! 0).isConstOf ``Val || (t.getArg! 0).isAppOf ``Owned || (t.getArg! 0).isAppOf ``Option)
  !aboutValues t && (unchanged || (t.find? fun e =>
    e.isAppOf ``Owned.ok || e.isAppOf ``Owned.region || e.isAppOf ``World.own || e.isAppOf ``World.full).isSome)

-- Who owns what doesn't depend on facts about values, such as that a list is
-- sorted. They can contain quantifiers that make the search slow.
def ownersOnly (g : MVarId) : MetaM MVarId := do
  unless aboutOwners (← g.withContext do instantiateMVars (← g.getType)) do return g
  let mut g ← g.casesAnd
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    if ← g.withContext do return aboutValues (← instantiateMVars d.type) && (← isProp d.type) then
      g ← g.tryClear d.fvarId
  return g

def closeOwned (g : MVarId) : TacticM Bool := g.withContext do
  let t0 ← IO.monoMsNow
  let saved ← saveState
  let whole := g
  let g := (← mkFreshExprSyntheticOpaqueMVar (← whole.getType)).mvarId!
  let start := g
  let g ← ownersOnly g
  let state ← if ← isTracingEnabledFor `goverify.owned then g.withContext do addMessageContextFull m!"{g}" else pure m!""
  let done ← closeWith g (← `(tactic| first | assumption | go_mem_owned_close))
  if done then
    -- One lemma per step. Otherwise each step copies the ones that it uses.
    let proof ← instantiateMVars (mkMVar start)
    let type ← instantiateMVars (← whole.getType)
    whole.assign (← if proof.hasExprMVar then pure proof else mkAuxTheorem type proof)
  else
    saved.restore
    trace[goverify.owned] "open: {state}"
  trace[goverify.owned] "close: {done} {(← IO.monoMsNow) - t0} ms"
  return done

-- Prove `t` with the facts about the steps up to `w`, or recall a proof.
def proveOwned (g : MVarId) (t w : Lean.Expr) : TacticM (Option Lean.Expr) := g.withContext do
  if let some p ← recallOwned t then return some p
  let m ← mkFreshExprSyntheticOpaqueMVar t
  unless ← closeOwned (← upTo m.mvarId! w) do return none
  let proof ← instantiateMVars m
  rememberOwned t proof
  return some proof

-- What a read returns if the last step stored or allocated this location.
def storedValue (g : MVarId) (t w : Lean.Expr) : TacticM (Option Lean.Expr) := g.withContext do
  let lemmas := [``Owned.heap_write, ``Owned.heap_alloc, ``Owned.at_eq, ``Owned.cells_at]
  let thms ← lemmas.foldlM (fun (s : SimpTheorems) n => s.addConst n) (← getSimpTheorems)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let mut whole := t
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && ty.getArg! 2 == w && (ty.getArg! 1).isAppOfArity ``World.write 3 then
      whole := inWorld t (ty.getArg! 1)
  let (r, _) ← Meta.simp whole ctx #[← Simp.getSimprocs]
  if (r.expr.find? fun e => e.isAppOf ``ite || e.isAppOf ``World.alloc || e.isAppOf ``World.write || e == t).isSome then return none
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq t r.expr)
  unless ← closeWith m.mvarId! (← `(tactic| (subst_vars; simp [GV.Mem.Owned.heap_write, GV.Mem.Owned.heap_alloc, GV.Mem.Owned.at_eq, GV.Mem.Owned.cells_at]))) do return none
  mkExpectedTypeHint (← instantiateMVars m) (← m.mvarId!.getType)

-- Once an unfolded value is known to be defined, its parts replace it.
partial def useParts (g : MVarId) (tried : Array Lean.Expr := #[]) : TacticM MVarId := g.withContext do
  -- Rewriting replaces the other facts, so look for the next one each time.
  for d in (← getLCtx).decls.toList.filterMap id |>.reverse do
    unless d.userName.eraseMacroScopes == `unfolded do continue
    let h := d.fvarId
    let ty ← instantiateMVars d.type
    -- A fact can hold because of an earlier one.
    unless ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOfArity ``Iff 2 && !tried.contains ty do continue
    let next ← g.withContext do
      let ok := (ty.getArg! 0).getArg! 0
      let some w := worldOf ok.appArg! | return none
      let some proof ← proveOwned g ok w | return none
      let parts ← mkAppM ``Iff.mp #[mkProj ``And 0 (.fvar h), proof]
      let rest := mkApp (mkProj ``And 1 (.fvar h)) proof
      let value ← mkAppM ``And.left #[rest]
      let region ← mkAppM ``funext #[← withLocalDeclD `l (mkConst ``Loc) fun l => do
        mkLambdaFVars #[l] (← mkAppM ``propext #[mkApp (← mkAppM ``And.left #[← mkAppM ``And.right #[rest]]) l])]
      let size ← mkAppM ``And.right #[← mkAppM ``And.right #[rest]]
      let (e, g) ← g.note `value value
      let (r, g) ← g.note `region region
      let (n, g) ← g.note `size size
      let (_, g) ← g.note `parts parts
      let (_, g) ← g.note `defined proof
      let g ← g.clear h
      return some (#[e, r, n], g)
    if let some (es, g') := next then
      return ← useParts (← es.foldlM rewriteOwned g') tried
    return ← useParts g (tried.push ty)
  return g

-- State owned values and reads in the earliest world that has them, and unfold
-- the values whose branch is known.
partial def ownedFacts (g : MVarId) (wide : Bool) (seen : Lean.ExprSet := {}) (fuel : Nat := 80) : TacticM MVarId := g.withContext do
  if fuel == 0 then return g
  let all ← ownedTerms g
  for t in all do
    if seen.contains t then continue
    let seen := seen.insert t
    let some w := worldOf t | continue
    if t.isAppOfArity ``World.heap 2 then
      if let some e ← storedValue g t w then
        let (e, g) ← g.note `same e
        return ← ownedFacts (← rewriteOwned g e) wide seen (fuel - 1)
    else if let some x ← unchanged w then
      -- Nothing was written since `x`, so the value needs no unfolding.
      let goal ← mkEq t (inWorld t x)
      if let some proof ← proveOwned g goal w then
        let (e, g) ← g.note `same proof goal
        return ← ownedFacts (← rewriteOwned g e) wide seen (fuel - 1)
    if t.isAppOfArity ``World.heap 2 then pure ()
    else if let some g ← openOwned g t wide then
      -- What the function starts with is known to be defined.
      let g ← if (← before w).isEmpty then useParts g else pure g
      return ← ownedFacts g wide seen (fuel - 1)
    -- Carry the value forward from the world that knows it, one step at a time.
    let mut steps ← stepsBack t w all
    if t.isAppOfArity ``World.heap 2 then
      for i in [1:steps.size] do
        if (← storedValue g (inWorld t steps[i]!) steps[i]!).isSome then
          steps := steps.extract 0 (i + 1)
          break
    let mut now := g
    for i in (List.range (steps.size - 1)).reverse do
      let next ← now.withContext do
        let goal ← mkEq (inWorld t steps[i]!) (inWorld t steps[i+1]!)
        let t0 ← IO.monoMsNow
        let proof ← proveOwned now goal steps[i]!
        trace[goverify.owned] "{proof.isSome} {(← IO.monoMsNow) - t0} ms {fuel}: {goal}"
        let some proof := proof | return none
        let (e, g) ← now.note `same proof goal
        return some (← rewriteOwned g e)
      let some g := next | break
      now := g
    return ← ownedFacts now wide seen (fuel - 1)
  return g

def mentionsOwned (g : MVarId) : MetaM Bool := g.withContext do
  let owned := Vcs.ownedExt.getState (← getEnv)
  if owned.isEmpty then return false
  let hit (e : Lean.Expr) := (e.find? fun t => t.isConst && owned.contains t.constName!).isSome
  if hit (← instantiateMVars (← g.getType)) then return true
  (← getLCtx).anyM fun d => return hit (← instantiateMVars d.type)

-- What the conditions of the program say about pointers and numbers: a branch
-- `p.nil ∨ q.nil` once `p.nil` is known, and how two numbers that it compares are ordered.
def useConditions (g : MVarId) : TacticM MVarId := do
  let mut g ← g.casesAnd
  let asksNil (t : Lean.Expr) : Bool := (t.find? (·.isAppOf ``Ref.nil)).isSome && !(t.find? (·.isAppOf ``World.own)).isSome
  let decided (t : Lean.Expr) : Bool := t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``Ref.nil && (t.getArg! 2).isConst
  let (facts, open_) ← g.withContext do
    let mut facts := #[]
    let mut open_ := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if decided t then facts := facts.push d.fvarId
      else if t.isAppOfArity ``Or 2 && asksNil t then open_ := open_.push d.fvarId
    return (facts, open_)
  if !facts.isEmpty && !open_.isEmpty then
    g ← g.withContext do
      let mut thms ← getSimpTheorems
      for f in facts do thms ← thms.add (.fvar f) #[] (.fvar f)
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      try
        let (some (_, g'), _) ← simpGoal g ctx (simplifyTarget := false) (fvarIdsToSimp := open_) | return g
        return g'
      catch _ => return g
  let pairs ← g.withContext do
    let mut pairs : Array (Lean.Expr × Lean.Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let t ← instantiateMVars d.type
      if aboutValues t then continue
      let some lt := t.find? fun e => (e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4) && !e.hasLooseBVars &&
        (e.getArg! 2).isAppOfArity ``BitVec.toInt 2 && (e.getArg! 3).isAppOfArity ``BitVec.toInt 2 | continue
      let pair := ((lt.getArg! 2).appArg!, (lt.getArg! 3).appArg!)
      unless pairs.contains pair || pairs.contains (pair.2, pair.1) do pairs := pairs.push pair
    return pairs
  for (a, b) in pairs do
    g := (← g.withContext do g.note `ordered (← mkAppM ``Owned.ordered #[a, b])).2
  return g

-- State a condition about owned values in terms of their parts.
def prepareOwned (g : MVarId) (wide : Bool) : TacticM (Option MVarId) := do
  let some gs ← runOn g (← `(tactic| try simp only [GV.Mem.Sep, not_false_eq_true, false_implies, implies_true, true_and, and_true] at *)) | return some g
  let some g := gs.head? | return none
  useParts (← ownedFacts (← useConditions (← dropUnused g)) wide)

elab "go_mem_unfold_owned" : tactic => do
  let rest := (← getGoals).tail
  let some g ← prepareOwned (← getMainGoal) true | setGoals rest
  setGoals (g :: rest)

/-! ### Goals -/

-- Replace a pointer by one that a fact states it equals, such as a result
-- under `ensures result == p`.
partial def unifyPointers (g : MVarId) (fuel : Nat) (used : Array Lean.Expr := #[]) :
    TacticM MVarId := do
  if fuel == 0 then return g
  let facts ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun
      | some d => do
        if d.isImplementationDetail then return none
        let ty ← instantiateMVars d.type
        if (ty.find? (·.isAppOf ``Ref)).isSome && (← isProp ty) then
          return some (← conjuncts d.toExpr ty)
        return none
      | none => return none
  for (h, ty) in facts.toArray.flatten do
    let some (ref, p, q) := ty.eq? | continue
    unless ref.isAppOfArity ``Ref 1 do continue
    if p == q || p.hasLooseBVars || q.hasLooseBVars || used.contains ty then continue
    let g' ← g.withContext do
      let eq ← if (q.find? (· == p)).isNone then pure h else mkEqSymm h
      return (← g.note `equal eq)
    if let some (some g'') ← observing? (rewriteAll g'.2 g'.1) then
      return ← unifyPointers g'' (fuel - 1) (used.push ty)
  return g

macro "go_mem_dict" : tactic => `(tactic| (
  try subst_vars
  try simp (disch := first | with_reducible assumption | with_reducible exact Ne.symm ‹_› | go_mem_fact) only
    [GV.Mem.Dict.entries_update, GV.Mem.Dict.entries_update_as, GV.Mem.Dict.find_other]
  try simp (disch := first | with_reducible assumption | go_mem_fact) only [GV.Mem.Dict.value_update,
    GV.DictOf.get_update, GV.Mem.Dict.entries_update, List.find?_cons, beq_self_eq_true, if_true]
  first
    | done
    | rfl
    | (split <;> simp [*]; done)
    -- The lookup in the map before the store decides the goal.
    | (simp only [GV.Mem.Dict.get_value] at *
       generalize List.find? _ _ = found at *
       cases found <;> (simp at *; try assumption); done)))

-- What a map that the function allocated holds after a chain of stores.
macro "go_mem_new_map" : tactic => `(tactic| (
  try subst_vars
  simp only [GV.Mem.Dict.entries_new, GV.Mem.Dict.entries_store_new, GV.Mem.Dict.find_store,
    GV.Mem.Dict.found_ite]
  try simp only [List.find?_nil, List.filter_cons, List.filter_nil]
  repeat' split
  all_goals first
    | rfl
    | (simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at *
       first
         | contradiction
         | (subst_vars; first | rfl | contradiction | (simp; done))
         | (simp [*]; done))))

-- A goal about a value that depends on conditions, such as an element of a
-- literal at a variable position.
macro "go_mem_conditions" : tactic => `(tactic| (
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp; done) | (simp [*]; done)))

theorem _root_.GV.Mem.Mem.dec_position [Mem α] {w : World} {id i j : Nat} (h : i = j) :
    (Mem.dec (w.heap (id, i)) : α) = Mem.dec (w.heap (id, j)) := h ▸ rfl

-- An element of a slice literal, at a known position or one that the context
-- bounds.
macro "go_mem_literal" : tactic => `(tactic| (
  try subst_vars
  simp (disch := omega) only [GV.Mem.World.write_heap, GV.Mem.World.alloc_heap, GV.Mem.World.alloc_next,
    GV.Mem.listed_apply, GV.Mem.Mem.dec_enc, List.getD_cons_zero, List.getD_cons_succ, GV.Mem.freshSlice_at,
    GV.Mem.freshSlice_id, Prod.mk.injEq, if_neg, if_pos, ↓reduceIte, and_false, false_and, and_true, true_and,
    Nat.reduceEqDiff]
  first
    | done
    | rfl
    | (simp only [List.getD, List.getElem?_cons]
       repeat' split
       all_goals first | rfl | (exfalso; omega) | (simp [*]; done))))

-- Each index selects from the built-in closers applicable to the current
-- leaf. Abort a stale replay immediately and retry the whole condition.
def tryClosers (g : MVarId) (steps : List (TSyntax `tactic)) : TacticM Bool := do
  let hint := (← Replay.session.get).bind fun s => s.preferred[s.chosen.size]?
  let mut chosen := none
  if let some previous := hint then
    if let some i := previous then
      let some tac := steps[i]? | throwError "replay step no longer available"
      unless ← closes g tac do throwError "replay step no longer closes the goal"
      chosen := some i
  else
    for tac in steps, i in [0:steps.length] do
      if ← closes g tac then
        chosen := some i
        break
  Replay.session.modify fun s => s.map fun r => { r with chosen := r.chosen.push chosen }
  return chosen.isSome

attribute [go_mem_lemmas] List.take_zero List.take_of_length_le
  List.nil_append List.append_nil Slice.length_contents Slice.getElem_contents
  BitVec.add_zero BitVec.zero_add Int.add_zero Int.zero_add
  Int.natCast_add Int.cast_ofNat_Int

-- A prefix that a loop extended by one element. The bound keeps a prefix with
-- all elements in the form of `List.take_of_length_le`.
@[go_mem_lemmas] theorem take_next {l : List α} {i : Nat} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by simp

-- Whether a proposition places a location in a region.
def region? (t : Lean.Expr) : Bool :=
  t.isAppOfArity ``Slice.region 5 || t.isAppOfArity ``Ref.region 3 || t.isAppOfArity ``Ref.field 4 ||
    t.isAppOfArity ``Dict.region 4

mutual
-- Split a goal into its conjuncts, the cases of a disjunction and the
-- cases of bound variables, and close each part with a directed step.
-- Return the parts that stay open.
partial def closeParts (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  if t.isForall then
    -- A location in a slice's region is one of its positions.
    if t.bindingDomain!.consumeMData.isAppOfArity ``Slice.region 5 then
      let (_, g') ← g.intro `inRegion
      let (i, at_, nil, lo, hi) := (mkIdent `i, mkIdent `at_i, mkIdent `nonnil, mkIdent `lo, mkIdent `hi)
      if let some [g''] ← runOn g' (← `(tactic| (
          obtain ⟨$i, $at_, $nil, $lo, $hi⟩ := GV.Mem.Slice.region_exists $(mkIdent `inRegion)
          subst $at_
          clear $(mkIdent `inRegion)
          try simp only [Int.toNat_natCast, Int.toNat_zero, Int.reduceToNat] at $lo:ident $hi:ident))) then
        return ← closeParts g''
      return ← closeParts g'
    -- The same for the region of a pointer, and for each of several borrows.
    if t.bindingDomain!.consumeMData.isAppOfArity ``Ref.region 3 then
      let (_, g') ← g.intro `inRegion
      let (j, at_, nil) := (mkIdent `slot, mkIdent `at_slot, mkIdent `nonnil)
      if let some [g''] ← runOn g' (← `(tactic| (
          obtain ⟨$j, $at_, $nil⟩ := GV.Mem.Ref.region_elim $(mkIdent `inRegion)
          subst $at_
          clear $(mkIdent `inRegion)))) then
        return ← closeParts g''
      return ← closeParts g'
    if t.bindingDomain!.consumeMData.isAppOfArity ``Ref.field 4 then
      let (_, g') ← g.intro `inField
      let (at_, nil) := (mkIdent `at_field, mkIdent `nonnil)
      if let some [g''] ← runOn g' (← `(tactic| (
          obtain ⟨$at_, $nil⟩ := GV.Mem.Ref.field_elim $(mkIdent `inField)
          subst $at_
          clear $(mkIdent `inField)))) then
        return ← closeParts g''
      return ← closeParts g'
    if t.bindingDomain!.consumeMData.isAppOfArity ``Dict.region 4 then
      let (_, g') ← g.intro `inMap
      let (at_, nil) := (mkIdent `at_map, mkIdent `nonnil)
      if let some [g''] ← runOn g' (← `(tactic| (
          obtain ⟨$at_, $nil⟩ := GV.Mem.Dict.region_elim $(mkIdent `inMap)
          subst $at_
          clear $(mkIdent `inMap)))) then
        return ← closeParts g''
      return ← closeParts g'
    -- A borrow with a condition: the condition, then the region.
    let dom := t.bindingDomain!.consumeMData
    if dom.isAppOfArity ``And 2 && region? (dom.getArg! 1) then
      if let some gs ← runOn g (← `(tactic| refine And.rec ?_)) then
        return (← gs.mapM closeParts).flatten
    if t.bindingDomain!.consumeMData.isAppOfArity ``Or 2 then
      if let some gs ← runOn g (← `(tactic| refine Or.rec ?_ ?_)) then
        return (← gs.mapM closeParts).flatten
    let (h, g') ← g.intro t.bindingName!.eraseMacroScopes
    -- A new fact in the same form as the program's hypotheses.
    if ← g'.withContext do isProp (← h.getType) then
      let g'' ← g'.rename h `fact
      let saved ← saveState
      let g3 ← match ← runOn g'' (← `(tactic| go_mem_words at $(mkIdent `fact):ident)) with
        | some [g3] => pure g3
        | _ => saved.restore; pure g''
      -- The lengths a postcondition states, such as `r.size = n + 1`.
      let rules ← g3.withContext do
        (← getLCtx).decls.toList.filterMapM fun
          | some d => do
            -- The fact would rewrite itself to `True`.
            if d.isImplementationDetail || d.userName == `fact then return none
            let ty ← instantiateMVars d.type
            let isEq := ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``Slice.size 2
            return if isEq && !(ty.getArg! 2).containsFVar d.fvarId then some (mkIdent d.userName) else none
          | none => return none
      let g3 ← if rules.isEmpty then pure g3 else do
        let saved ← saveState
        let rs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← rules.toArray.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
        match ← runOn g3 (← `(tactic| simp only [$rs,*] at $(mkIdent `fact):ident)) with
          | some [g4] => pure g4
          | _ => saved.restore; pure g3
      -- A range that starts at a position has no negative part.
      let absurd_ ← g3.withContext do
        let some d := (← getLCtx).findFromUserName? `fact | return false
        return (← instantiateMVars d.type).isConstOf ``False
      if absurd_ then
        if ← closes g3 (← `(tactic| contradiction)) then return []
      -- A bound `i < k + 1`: the positions below `k`, and `k` itself.
      let saved ← saveState
      let fact := mkIdent `fact
      if let some gs ← runOn g3 (← `(tactic| (
          refine (Nat.lt_add_one_iff_lt_or_eq.mp $fact).elim (fun $fact => ?_) (fun $fact => ?_)
          rotate_left
          subst $fact
          rotate_right))) then
        if gs.length == 2 then
          let tag ← g3.getTag
          for g' in gs do g'.setTag tag
          return (← gs.mapM closeParts).flatten
      saved.restore
      return ← closeParts g3
    return ← closeParts g'
  if t.isAppOfArity ``And 2 then
    match ← runOn g (← `(tactic| constructor)) with
    | some gs => return (← gs.mapM closeParts).flatten
    | none => return [g]
  if t.isConstOf ``False then
    if ← closes g (← `(tactic| contradiction)) then return []
  -- Two regions without a common location.
  if t.isAppOfArity ``Sep 2 then
    if ← closes g (← `(tactic| go_mem_fact)) then return []
    let saved ← saveState
    let g' ← g.change (← instantiateMVars (← unfoldDefinition t))
    let (l, g') ← g'.intro `l
    let (_, g') ← g'.intro `inFirst
    if let some [g'] ← runOn g' (← `(tactic| (intro inSecond; try dsimp only at *))) then
      if ← clash g' (.fvar l) 2 then return []
    saved.restore
    -- The regions of stored pointers, read before stores to other locations.
    if (t.find? (·.isConstOf ``World.heap)).isSome then
      if let some [g'] ← runOn g (← `(tactic| go_mem_rebase)) then
        let mut g' := g'
        for _ in [0:4] do
          if let some next ← readApart g' then g' := next
        if ← closes g' (← `(tactic| go_mem_fact)) then return []
      saved.restore
    return [g]
  if t.isAppOfArity ``Exists 2 then
    let p := t.getArg! 1
    -- A witness: a position the goal reads, zero, or the witness of an
    -- existential hypothesis.
    let pos ← collectPositions p
    for c in pos.push (mkNatLit 0) do
      if let some gs ← witness g p c then return gs
    let mut exists_ := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      for (q, ty) in ← factClose.conjunctsOf d.toExpr d.type do
        if ty.isAppOfArity ``Exists 2 then exists_ := exists_.push (q, ty)
    for (q, ty) in exists_ do
      let saved ← saveState
      let (_, g0) ← g.note `wit_fact q ty
      let (wit, spec) := (mkIdent `wit, mkIdent `wit_spec)
      if let some [g'] ← runOn g0 (← `(tactic| (
          obtain ⟨$wit, $spec⟩ := $(mkIdent `wit_fact):ident
          try go_mem_words at $spec:ident))) then
        let w ← g'.withContext do return (← getLCtx).findFromUserName? `wit
        if let some w := w then
          if let some gs ← witness g' p w.toExpr then
            if gs.isEmpty then return []
      saved.restore
    -- A position the program read on the way here.
    let mut read := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      for c in closedPositions (← instantiateMVars d.type) do
        unless pos.contains c || read.contains c do read := read.push c
    for c in read do
      if let some gs ← witness g p c then return gs
    return [g]
  -- A closed statement, such as `127 + 1 = 128` after a substitution.
  if !t.hasFVar && !t.hasMVar then
    if ← closes g (← `(tactic| decide)) then return []
  -- The contents of a map after a store.
  if (t.find? fun e => e.isAppOf ``Dict.value || e.isAppOf ``Dict.entries).isSome then
    if ← closes g (← `(tactic| go_mem_dict)) then return []
    if (t.find? fun e => e.isConstOf ``Dict.new).isSome then
      if ← closes g (← `(tactic| go_mem_new_map)) then return []
      if ← closes g (← `(tactic| (go_mem_rebase; go_mem_new_map))) then return []
  if t.isAppOfArity ``Iff 2 then
    match ← runOn g (← `(tactic| constructor)) with
    | some gs => return (← gs.mapM closeParts).flatten
    | none => return [g]
  if t.isAppOfArity ``Or 2 then
    for side in [← `(tactic| left), ← `(tactic| right)] do
      let saved ← saveState
      if let some [g'] ← runOn g side then
        if (← closeParts g').isEmpty then return []
      saved.restore
    -- Neither side alone: the second under the negation of the first.
    let saved ← saveState
    let case_ := mkIdent `case
    if let some [g'] ← runOn g (← `(tactic| (
        refine (Classical.em _).elim Or.inl (fun $case_ => Or.inr ?_)
        -- A word that equals a literal is that literal in every fact.
        try simp only [Classical.not_not, not_exists, not_or, not_and, Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq] at $case_:ident
        try subst $case_:ident))) then
      let split ← saveState
      if (← closeParts g').isEmpty then return []
      split.restore
      -- Its positions as natural numbers, also under a quantifier.
      if let some [g'] ← runOn g' (← `(tactic|
          simp +contextual (disch := omega) only [GV.signed_word, Int.toNat_natCast] at $case_:ident)) then
        if (← closeParts g').isEmpty then return []
      split.restore
      -- The case can settle a fact, such as `result == p` for a pointer.
      if let some gs ← runOn g' (← `(tactic| go_mem_branches)) then
        let gs ← gs.mapM (unifyPointers · 4)
        if (← gs.mapM closeParts).flatten.isEmpty then return []
    saved.restore
    if (t.find? fun e => e.isConstOf ``ite).isSome then
      if ← closes g (← `(tactic| go_mem_conditions)) then return []
    return [g]
  -- A read after a write: the positions decide whether they are the same, or
  -- the permissions keep them apart.
  if (sameLocation? t ``Nat).isSome then
    if let some [g'] ← runOn g (← `(tactic|
        simp (disch := omega) only [if_pos, if_neg, GV.Mem.Mem.dec_enc])) then
      return ← closeParts g'
  if let some g' ← readApart g then return ← closeParts g'
  match ← bytesOf t #[] with
  | some #[_] => if ← closes g (← `(tactic| go_mem_byte)) then return []
  | some #[_, _] =>
    -- The same byte read in two worlds, or facts that relate two bytes.
    if ← closes g (← `(tactic| (go_mem_rebase; go_mem_byte))) then return []
  | _ => pure ()
  -- The steps that can close a goal of this shape, cheap ones first.
  let heap := (t.find? fun e => e.isAppOfArity ``World.heap 2).isSome
  let reframed ← `(tactic| (
    go_mem_reframe
    first
      | go_mem_fact
      | go_mem_arith
      | go_mem_bounded
      | (go_mem_branches; first | go_mem_fact | go_mem_arith)))
  if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isAppOf ``MultisetOf && !(t.getArg! 1).isAppOf ``MultisetOf.of then
    -- Sums, differences and intersections of the same multisets.
    if ← closes g (← `(tactic| (
        apply MultisetOf.same
        intro a
        simp only [MultisetOf.count_add, MultisetOf.count_sub, MultisetOf.count_inter]
        omega))) then return []
  if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``MultisetOf.of then
    return ← if ← multisets g t then pure [] else pure [g]
  let field := (t.find? fun e =>
    e.isAppOfArity ``World.heap 2 && (e.getArg! 1).isAppOfArity ``Ref.at 3).isSome
  -- Equal or different words, through the bounds on their signed values.
  let signed ← if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isAppOf ``BitVec
    then pure [← `(tactic| go_mem_signed), ← `(tactic| go_mem_wrap)]
    else if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Bool then
      pure [← `(tactic| go_mem_bool)]
    else if t.isAppOfArity ``Not 1 && (t.getArg! 0).consumeMData.isAppOfArity ``Eq 3 &&
        ((t.getArg! 0).consumeMData.getArg! 0).isAppOf ``BitVec then
      pure [← `(tactic| (refine fun h => absurd (congrArg BitVec.toInt h) ?_; go_mem_signed))]
    else if (t.find? (·.isAppOf ``BitVec.toNat)).isSome then
      pure [← `(tactic| go_mem_unsigned)]
    else pure []
  let steps ← if (permission? t).isSome then
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_access),
        ← `(tactic| go_mem_fact)]
    -- A field of an object: calls keep it unless they write the object.
    else if field then
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_fact), reframed,
        ← `(tactic| go_mem_arith), ← `(tactic| go_mem_value), ← `(tactic| go_mem_bounded),
        ← `(tactic| go_mem_unframe)]
    else if heap && t.isAppOfArity ``Eq 3 then
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_fact),
        ← `(tactic| go_mem_value), ← `(tactic| go_mem_unframe), ← `(tactic| go_mem_bounded), reframed,
        -- One element at two equal positions.
        ← `(tactic| (with_reducible refine GV.Mem.Mem.dec_position ?_; go_mem_arith)), ← `(tactic| go_mem_arith)]
    else if heap then
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_fact),
        ← `(tactic| go_mem_arith), ← `(tactic| go_mem_bounded), ← `(tactic| go_mem_unframe), ← `(tactic| go_mem_value),
        reframed,
        -- A property of an element that a store to another position kept.
        ← `(tactic| (subst_vars; go_mem_heap; first | go_mem_fact | go_mem_bounded | go_mem_arith))]
    else
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_arith),
        ← `(tactic| go_mem_fact), ← `(tactic| go_mem_side),
        ← `(tactic| (apply GV.Automation.eqWordOfToInt <;> go_mem_arith)),
        ← `(tactic| go_mem_value), ← `(tactic| go_mem_bounded),
        ← `(tactic| (go_mem_held; go_mem_arith)),
        -- A new object differs from every earlier one.
        ← `(tactic| (
          with_reducible apply GV.Mem.Ref.ne_of_id
          go_mem_order)),
        ← `(tactic| (with_reducible apply GV.Mem.Ref.ne_of_nil; first | (left; go_mem_fact) | (right; go_mem_fact))),
        ← `(tactic| (with_reducible apply GV.Mem.Ref.eq_nil <;> go_mem_fact)),
        -- Words that do not wrap around, such as `n - i` below a loop bound.
        ← `(tactic| go_mem_signed)]
  if ← tryClosers g (steps ++ signed) then return []
  -- An unsigned value converted to a wider word, which its width bounds.
  if (t.find? fun e => e.isAppOfArity ``BitVec.ofInt 2 && (e.getArg! 1).isAppOf ``Nat.cast).isSome then
    if ← closes g (← `(tactic| (simp only [BitVec.ofInt_natCast]; go_mem_arith))) then return []
  if (t.find? fun e => e.isConstOf ``Arr.items || e.isConstOf ``Ref.same).isSome then
    if ← closes g (← `(tactic| go_mem_parts)) then return []
  if (t.find? fun e => e.isAppOfArity ``Eq 3 && (e.getArg! 0).isAppOf ``Arr).isSome then
    if ← closes g (← `(tactic| go_mem_arrays)) then return []
  if ← (← getLCtx).anyM fun d => return ((← instantiateMVars d.type).find? (·.isConstOf ``Iface.is)).isSome then
    if ← closes g (← `(tactic| go_mem_dynamic)) then return []
  -- Objects behind pointers, which may be new or shared by two pointers.
  let memory := (t.find? fun e => e.isConstOf ``World.heap || e.isConstOf ``World.own ||
    e.isConstOf ``World.full || e.isConstOf ``Sep || e.isConstOf ``World.next || e.isConstOf ``Ref.id).isSome
  -- A Boolean result that a branch has decided.
  if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Bool &&
      [t.getArg! 1, t.getArg! 2].any (fun b => b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
    if ← closes g (← `(tactic| (try subst_vars; simp [*, GV.word]; done))) then return []
  -- A slice literal, whose elements the context knows.
  if (t.find? fun e => e.isConstOf ``World.heap).isSome then
    let types ← (← getLCtx).decls.toList.filterMapM fun d? => d?.mapM fun d => instantiateMVars d.type
    if (t :: types).any fun e => (e.find? (·.isConstOf ``listed)).isSome then
      if ← closes g (← `(tactic| go_mem_literal)) then return []
  if (t.find? fun e => e.isConstOf ``ite).isSome then
    if ← closes g (← `(tactic| go_mem_conditions)) then return []
  -- A goal about results of calls can depend on a new object too.
  let object ← (← getLCtx).decls.toList.anyM fun d? => do
    let some d := d? | return false
    return !d.isImplementationDetail && ((← instantiateMVars d.type).find? (·.isAppOf ``Ref.new)).isSome
  if memory || object then
    if ← closes g (← `(tactic| go_mem_alias)) then return []
  -- Two structs are equal if their fields are.
  if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isAppOfArity ``Prod 2 then
    let saved ← saveState
    if let some gs ← runOn g (← `(tactic| (refine Prod.ext ?_ ?_ <;> dsimp only))) then
      if ← gs.allM fun g => return (← closeParts g).isEmpty then return []
    saved.restore
  for frames in [false, true] do
    let saved ← saveState
    if let some gs ← recursion g frames then
      if ← gs.allM fun g => return (← closeParts g).isEmpty then return []
    saved.restore
  return [g]

-- State the contents of each slice in the earliest world that has them.
partial def keepContents (g : MVarId) (fuel : Nat := 24) (changed := false) (failed : Lean.ExprSet := {}) :
    TacticM (MVarId × Bool) := g.withContext do
  if fuel == 0 then return (g, changed)
  let mut failed := failed
  let reads ← IO.mkRef (#[] : Array Lean.Expr)
  let collect (t : Lean.Expr) : MetaM Unit := t.forEach fun e => do
    if e.isAppOfArity ``Slice.contents 4 && !e.hasLooseBVars && !(← reads.get).contains e then
      reads.modify (·.push e)
  collect (← instantiateMVars (← g.getType))
  let mut frames := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Frame 4 then frames := frames.push (d.toExpr, ty)
    else if ← isProp ty then collect ty
  for (h, ty) in frames do
    for read in ← reads.get do
      let key := mkApp ty read
      if read.getArg! 2 != ty.getArg! 3 || failed.contains key then continue
      let saved ← saveState
      try
        let p ← mkAppOptM ``Frame.contents_held
          #[read.getArg! 0, read.getArg! 1, none, none, none, none, some h, read.getArg! 3]
        let (xs, _, _) ← forallMetaTelescopeReducing (← inferType p)
        if ← xs.allM fun x => return (← x.mvarId!.isAssigned) || (← closeParts x.mvarId!).isEmpty then
          let (e, g') ← g.note `kept_contents (← instantiateMVars (mkAppN p xs))
          if let some g'' ← rewriteAll g' e then
            return ← keepContents (← g''.tryClear e) (fuel - 1) true failed
      catch _ => pure ()
      saved.restore
      failed := failed.insert key
  return (g, changed)

-- Simplify the goal and the facts about a recursive definition with its rules
-- and the lemmas that are tagged `go_mem_lemmas`.
partial def recursion (g : MVarId) (frames : Bool) : TacticM (Option (List MVarId)) := g.withContext do
  let defs ← Lean.labelled `go_mem_recursion
  if defs.isEmpty then return none
  let recursive (e : Lean.Expr) : Bool := e.getAppFn.constName?.any defs.contains
  let mentions (e : Lean.Expr) : Bool := (e.find? recursive).isSome
  unless mentions (← instantiateMVars (← g.getType)) do return none
  let facts ← (← getLCtx).decls.toList.filterMapM fun d? => do
    let some d := d? | return none
    if d.isImplementationDetail || d.userName.hasMacroScopes then return none
    let ty ← instantiateMVars d.type
    return if mentions ty && (← isProp ty) then some (mkIdent d.userName) else none
  let mut g := g
  let mut changed := false
  if frames then
    let (g', kept) ← keepContents g
    unless kept do return none
    g := ((← runOn g' (← `(tactic| go_mem_rebase))).bind (·.head?)).getD g'
    changed := true
  for fact in facts do
    if let some [g'] ← runOn g (← `(tactic| simp (disch := (try simp only [go_mem_lemmas]); omega) only [go_mem_lemmas, GV.eval, GV.eval_both, GV.eval_either, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at $fact:ident)) then
      g := g'
      changed := true
  -- A fact about the same arguments under another name, such as `i` for `n`
  -- when a loop ends.
  let calls (g : MVarId) (goal : Bool) : MetaM (Array Lean.Expr) := g.withContext do
    let found ← IO.mkRef (#[] : Array Lean.Expr)
    let collect (t : Lean.Expr) : MetaM Unit := t.forEach fun e => do
      unless recursive e && !e.hasLooseBVars do return
      -- Not a partial application.
      if (← inferType e).isAppOf ``Expr then
        found.modify fun list => if list.contains e then list else list.push e
    if goal then collect (← instantiateMVars (← g.getType))
    else for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      if !d.isImplementationDetail && (← isProp ty) then collect ty
    found.get
  let wanted ← calls g true
  for known in (← calls g false).toList.take 8 do
    if wanted.contains known then continue
    for call in wanted.toList.take 8 do
      unless call.getAppFn == known.getAppFn do continue
      let saved ← saveState
      let eq ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← mkEq known call)
      if ← closes eq.mvarId! (← `(tactic| first | (congr 1 <;> omega) | (congr 2 <;> omega))) then
        let (e, g') ← g.note `same_call (← instantiateMVars eq)
        if let some (some g'') ← observing? (rewriteAll g' e) then
          g ← g''.tryClear e
          changed := true
          break
      saved.restore
  match ← runOn g (← `(tactic| simp (disch := (try simp only [go_mem_lemmas]); omega) only [go_mem_lemmas, GV.eval, GV.eval_both, GV.eval_either, beq_self_eq_true, beq_iff_eq, ↓reduceIte])) with
  | some gs => return some gs
  | none => return if changed then some [g] else none

-- Close an equation of two multisets `of l = of m`: the same sequence, two
-- elements exchanged, or one of these after a fact about `l` or `m`.
partial def multisets (g : MVarId) (t : Lean.Expr) (fuel : Nat := 2) : TacticM Bool := g.withContext do
  let norm ← `(tactic| try simp (config := { contextual := true }) (disch := omega) only [GV.Mem.Slice.contents_eq, GV.Mem.Slice.eq_contents,
    GV.Mem.Slice.getElem?_contents, GV.Mem.Slice.length_contents, GV.nth_set, GV.nth_append,
    GV.nth_cons, GV.nth_nil, GV.nth_take, GV.nth_drop, List.length_set, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, if_pos, if_true, Option.some.injEq])
  let all (gs : List MVarId) : TacticM Bool := do
    for g in gs do
      if ← g.isAssigned then continue
      let some gs ← runOn g norm | return false
      for g in gs do
        unless (← closeParts g).isEmpty do return false
    return true
  let saved ← saveState
  try if ← all (← g.apply (← mkConstWithFreshMVarLevels ``congrArg)) then return true
  catch _ => pure ()
  saved.restore
  let mut positions := #[]
  -- The positions that the program stores to.
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``World do continue
    for e in collectPositions.subterms (ty.getArg! 1) do
      if e.isAppOfArity ``World.write 3 && (e.getArg! 1).isAppOfArity ``Slice.at 3 then
        let i := (e.getArg! 1).getArg! 2
        unless positions.contains i do positions := positions.push i
  for i in positions do
    for j in positions do
      try
        let lemma := mkConst ``MultisetOf.of_eq_swap
        let (args, _, _) ← forallMetaTelescopeReducing (← inferType lemma) (some 5)
        args[3]!.mvarId!.assign i
        args[4]!.mvarId!.assign j
        if ← all (← g.apply (mkAppN lemma args)) then return true
      catch _ => pure ()
      saved.restore
  if fuel == 0 then return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    for (h, ty) in ← factClose.conjunctsOf d.toExpr d.type do
      unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOf ``MultisetOf.of do continue
      unless ← withReducible (isDefEq (ty.getArg! 2) (t.getArg! 2)) do continue
      let rest ← mkEq (t.getArg! 1) (ty.getArg! 1)
      let m ← mkFreshExprSyntheticOpaqueMVar rest
      if ← multisets m.mvarId! rest (fuel - 1) then
        g.assign (← mkEqTrans m h)
        return true
      saved.restore
  return false

-- Close `∃ i, p i` with the witness `c`: the parts of `p c` that stay open,
-- or none if any does.
partial def witness (g : MVarId) (p c : Lean.Expr) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let m ← g.withContext do
      let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[c])
      g.assign (← mkAppOptM ``Exists.intro #[none, some p, some c, some m])
      pure m
    -- Reads at the witness in the form the hypotheses have.
    let gs ← match ← runOn m.mvarId! (← `(tactic| go_mem_words)) with
      | some gs => pure gs
      | none => pure [m.mvarId!]
    if (← gs.mapM closeParts).flatten.isEmpty then return some []
  catch _ => pure ()
  saved.restore
  return none
end

-- Substitute the first definition `e = x` of the context, if any.
def substDef (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    if (ty.getArg! 0).isConstOf ``World then continue
    -- `e = x` or `x = e` for a variable `x` that `e` does not mention.
    let (lhs, rhs) := ((ty.getArg! 1).consumeMData, (ty.getArg! 2).consumeMData)
    let pick : Option (FVarId × Bool) := match rhs, lhs with
      | .fvar x, _ => some (x, true)
      | _, .fvar x => some (x, false)
      | _, _ => none
    let some (x, symm) := pick | continue
    if (if symm then lhs else rhs).containsFVar x then continue
    try return some (← substCore g d.fvarId (symm := symm)).2
    catch _ => pure ()
  return none

-- Substitute value definitions `e = x`, such as a counter step, but keep
-- worlds folded: their definitions are long chains of writes.
elab "go_mem_defs" : tactic => do
  let rest := (← getGoals).tail
  let mut g ← getMainGoal
  -- A substitution replaces the hypotheses that depend on it, so look the
  -- next definition up in the new context.
  let mut next := some g
  while next.isSome do
    next ← substDef g
    if let some g' := next then g := g'
  setGoals (g :: rest)

-- Replace each Go int of the context that isn't negative by a natural number
-- of the same name. Lengths, positions and loop counters then follow linear
-- arithmetic over naturals, and a wrap-around stays visible as a bound.
elab "go_mem_naturals" : tactic => do
  let rest := (← getGoals).tail
  let mut g ← getMainGoal
  let mut changed := false
  let vars ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun d? => do
      let some d := d? | return none
      if d.isImplementationDetail then return none
      let ty := (← instantiateMVars d.type).consumeMData
      let word := ty.isConstOf ``GV.Word || ty.isAppOfArity ``BitVec 1 && (ty.getArg! 0).nat? == some 64
      return if word then some d.userName else none
  for name in vars do
    let x := mkIdent name
    let some [g'] ← runOn g (← `(tactic| (
      have nonneg : 0 ≤ BitVec.toInt $x := by first | with_reducible assumption | omega
      obtain ⟨$x, bound, $(mkIdent `rfl)⟩ := GV.Automation.natural nonneg
      clear nonneg))) | continue
    g := g'
    changed := true
  unless changed do throwError "go_mem_naturals: no Go int is known to be nonnegative"
  -- State the facts about them over naturals too. One bound can depend on
  -- another, so a second pass uses the results of the first.
  for _ in [0:2] do
    let facts ← g.withContext do
      (← getLCtx).decls.toList.filterMapM fun d? => do
        let some d := d? | return none
        if d.isImplementationDetail || d.userName.hasMacroScopes then return none
        let ty ← instantiateMVars d.type
        unless ← isProp ty do return none
        if ty.isAppOf ``Start || ty.isAppOf ``Frame || (ty.find? (·.isConstOf ``GV.word)).isNone then return none
        return some (mkIdent d.userName)
    for fact in facts do
      if let some [g'] ← runOn g (← `(tactic| go_mem_words at $fact:ident)) then g := g'
  setGoals (g :: rest)

-- Close a goal whose parts hypotheses state or grant directly.
partial def cheap (g : MVarId) : TacticM Bool := do
  let t := (← g.withContext do instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let some gs ← runOn g (← `(tactic| constructor)) | return false
    for g in gs do unless ← cheap g do return false
    return true
  closes g (← if (permission? t).isSome then `(tactic| go_mem_access)
    else `(tactic| first | go_mem_fact | go_mem_arith))

-- A condition under which the contract grants or needs memory, as in
-- `p ≠ q implies write(q)`, that no hypothesis decides yet.
def openGrant? (g : MVarId) : MetaM (Option Lean.Expr) := g.withContext do
  let ctx ← getLCtx
  let mut known := #[]
  for d in ctx do unless d.isImplementationDetail do known := known.push (← instantiateMVars d.type)
  for ty in known do
    unless ty.isForall && ty.bindingDomain!.isConstOf ``Loc do continue
    let guarded := ty.find? fun e => e.isAppOfArity ``And 2 &&
      !(e.getArg! 0).hasLooseBVars && (e.getArg! 1).hasLooseBVars && !known.contains (e.getArg! 0)
    if let some e := guarded then
      let mut c := (e.getArg! 0).consumeMData
      while c.isAppOfArity ``Not 1 do c := (c.getArg! 0).consumeMData
      unless known.contains c || known.contains (mkNot c) || c.isAppOfArity ``And 2 do return some c
  return none

-- Close an equation between two values that are read in different worlds:
-- follow each back to the earliest world that has it. This looks at the goal
-- alone, unlike `go_mem_rebase`.
def followed (g : MVarId) : TacticM Bool := do
  let reads (t : Lean.Expr) := (t.find? (·.isAppOfArity ``World.heap 2)).isSome
  let t := (← g.withContext do instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Eq 3 && reads (t.getArg! 1) && reads (t.getArg! 2) do return false
  let mut g ← substWorlds g
  for _ in [0:frameDepth] do
    let before ← g.withContext do instantiateMVars (← g.getType)
    match ← runOn g (← `(tactic| go_mem_heap)) with
    | some [g'] => g := g'
    | some _ => return true
    | none => pure ()
    while true do
      let some g' ← readApart g | break
      g := g'
    g ← reframe g frameDepth
    if (← g.withContext do instantiateMVars (← g.getType)) == before then break
  closes g (← `(tactic| with_reducible rfl))

-- The parts `closeParts` leaves, tried again with the facts the branch
-- conditions decide. An infinite loop has no exit to prove anything about.
partial def closeAll (g : MVarId) : TacticM (List MVarId) := do
  let vacuous ← g.withContext do
    (← getLCtx).anyM fun d => do
      let ty ← instantiateMVars d.type
      return ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isConstOf ``Bool.true &&
        (ty.getArg! 2).isConstOf ``Bool.false
  if vacuous then
    if ← closes g (← `(tactic| contradiction)) then return []
  -- After a call or a loop, state every value in the earliest world first:
  -- a frame then relates no two descriptions of the same value.
  let framed ← g.withContext do
    (← getLCtx).anyM fun d => return (← instantiateMVars d.type).isAppOfArity ``Frame 4
  if framed then
    let saved ← saveState
    if ← cheap g then return []
    saved.restore
    if ← followed g then return []
    saved.restore
    -- A goal about permissions alone gets by without it more often.
    let reads := ((← g.withContext do instantiateMVars (← g.getType)).find? (·.isAppOfArity ``World.heap 2)).isSome
    if reads then
      if ← rebased g then return []
      saved.restore
  let parts ← closeParts (← unifyPointers g 4)
  let parts ← parts.mapM fun part => do
    let saved ← saveState
    if let some gs ← runOn part (← `(tactic| go_mem_branches)) then
      -- A condition can also decide that two pointers are equal.
      let gs ← gs.mapM (unifyPointers · 4)
      if (← gs.mapM closeParts).flatten.isEmpty then return []
    saved.restore
    if ← rebased part then return []
    saved.restore
    if let some c ← openGrant? part then
      let (yes, no) ← part.byCases c
      if (← closeAll yes.mvarId).isEmpty then
        if (← closeAll no.mvarId).isEmpty then return []
      saved.restore
    return [part]
  return parts.flatten
where
  -- Close a goal whose values are stated in the earliest world.
  rebased (g : MVarId) : TacticM Bool := do
    let some gs ← runOn g (← `(tactic| (go_mem_rebase; try go_mem_defs))) | return false
    let some g := gs.head? | return true
    let g ← unifyPointers g 4
    -- Most conditions follow now from the branch conditions alone.
    let saved ← saveState
    if ← cheap g then return true
    saved.restore
    if let some gs ← runOn g (← `(tactic| go_mem_branches)) then
      if ← (← gs.mapM (unifyPointers · 4)).allM cheap then return true
    saved.restore
    let parts ← closeParts g
    for part in parts do
      let gs := (← runOn part (← `(tactic| go_mem_branches))).getD [part]
      let gs ← gs.mapM (unifyPointers · 4)
      for part in (← gs.mapM closeParts).flatten do
        -- Under the opposite of a comparison, two positions can be the same,
        -- so that what is known about their elements contradicts.
        let some gs ← runOn part (← `(tactic| first
          | go_mem_positions
          | (refine Classical.byContradiction fun opposite => ?_; go_mem_positions))) | return false
        unless (← gs.mapM closeParts).flatten.isEmpty do return false
    return true

register_option goverify.goalHeartbeats : Nat := {
  defValue := 0
  descr := "heartbeat budget for each go_mem_close (0 uses only the theorem limit)"
}

-- The condition can depend on the body of a folded definition.
def closeUnfolded (g : MVarId) : TacticM Bool := do
  let some gs ← runOn g (← `(tactic| (go_mem_unfold; try go_mem_naturals; try go_mem_words)))
    | return false
  gs.allM fun goal => return (← closeAll goal).isEmpty

-- Retry the winning route on the current goal. Reserve most of the
-- remaining budget for ordinary search if the old route no longer fits.
def replay (g : MVarId) (route : Replay.Route) : TacticM Bool := do
  let saved ← saveState
  let lost ← lostValues.get
  let shares ← provedShares.get
  let core ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - core.initHeartbeats
  let limit := if core.maxHeartbeats == 0 then 0 else used + (core.maxHeartbeats - used) / 4
  let attempt : TacticM Bool := do
    match route with
    | .fact => closes g (← `(tactic| go_mem_fact))
    | .arith => closes g (← `(tactic| go_mem_arith))
    | .access => closes g (← `(tactic| go_mem_access))
    | .search => return (← closeAll g).isEmpty
    | .unfoldDefs => closeUnfolded g
  let ok ← tryCatchRuntimeEx
    (withTheReader Core.Context ({ · with maxHeartbeats := limit }) attempt)
    fun ex => do
      if !ex.isRuntime || ex.isMaxHeartbeat || ex.isMaxRecDepth then return false
      throw ex
  if ok then
    Replay.session.modify fun s => s.map fun r => { r with preferred := #[] }
    return true
  saved.restore
  failedSearches.set {}
  lostValues.set lost
  provedShares.set shares
  Replay.resetSteps
  return false

-- A statement about all positions of a sequence, or about each position and an
-- earlier one, is one about its elements. Unlike a position, an element of a
-- concatenation belongs to one of the parts.
simproc_decl overElements (_) := fun e => do
  let .forallE n nat (.forallE _ bound body _) _ := e | return .continue
  unless nat.isConstOf ``Nat && bound.isAppOfArity ``LT.lt 4 && (bound.getArg! 2) == .bvar 0 do return .continue
  let size := bound.getArg! 3
  unless size.isAppOfArity ``List.length 2 && !size.hasLooseBVars && !body.hasLooseBVar 0 do return .continue
  let l := size.appArg!
  let body := body.lowerLooseBVars 1 1
  let α ← instantiateMVars (size.getArg! 0)
  -- `t` with an element in place of what it reads at position `i`.
  let element (t : Lean.Expr) (i x : Lean.Expr) : Option (Lean.Expr × Lean.Expr) := do
    let read ← t.find? fun s => s.isAppOfArity ``List.getD 4 && s.getArg! 1 == l && s.getArg! 2 == i && !(s.getArg! 3).hasLooseBVars
    let t := t.replace fun s => if s == read then some x else none
    if (t.find? (· == i)).isSome then none else some (t, read.getArg! 3)
  withLocalDeclD n nat fun i => withLocalDeclD `x α fun x => do
    let body := body.instantiate1 i
    if let some (p, d) := element body i x then
      let P ← mkLambdaFVars #[x] p
      let proof ← mkAppOptM ``Owned.all_mem #[α, l, d, P]
      let inside ← mkArrow (← mkAppM ``Membership.mem #[l, x]) p
      return .visit { expr := ← mkForallFVars #[x] inside, proof? := ← mkPropExt proof }
    let .forallE m nat (.forallE _ bound body _) _ := body | return .continue
    unless nat.isConstOf ``Nat && bound.isAppOfArity ``LT.lt 4 && (bound.getArg! 2) == .bvar 0 && bound.getArg! 3 == i && !body.hasLooseBVar 0 do return .continue
    withLocalDeclD m nat fun j => withLocalDeclD `y α fun y => do
      let body := (body.lowerLooseBVars 1 1).instantiate1 j
      let some (p, d) := element body i x | return .continue
      let some (p, d') := element p j y | return .continue
      unless d == d' do return .continue
      let R ← mkLambdaFVars #[y, x] p
      return .visit { expr := ← mkAppM ``List.Pairwise #[R, l], proof? := ← mkPropExt (← mkAppOptM ``Owned.all_pairs #[α, l, d, R]) }

-- Close a goal about owned values that is stated in terms of their parts.
partial def finishOwned (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  if ← attempt g then return true
  saved.restore
  return false
where
  attempt (g : MVarId) : TacticM Bool := do
    let some gs ← runOn g (← `(tactic| try simp only [GV.Mem.Owned.has_mem, GV.Mem.Owned.not_mem, overElements, List.pairwise_append, List.pairwise_cons, List.forall_mem_cons, List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and, Bool.not_eq_true, decide_eq_true_eq, List.append_nil, List.nil_append] at *)) | return false
    gs.allM split
  split (g : MVarId) : TacticM Bool := do
    let t := (← g.withContext do instantiateMVars (← g.getType)).consumeMData
    if t.isAppOfArity ``And 2 then
      let some gs ← runOn g (← `(tactic| constructor)) | return false
      return ← gs.allM split
    let gs := (← recursion g false).getD [g]
    gs.allM closeOwned

-- A goal or a condition of the program can ask whether a structure is empty.
-- If that is open, it needs both cases.
partial def splitOwned (g : MVarId) (wide : Bool) (fuel : Nat := 2) : TacticM Bool := g.withContext do
  if fuel == 0 then return false
  let all ← ownedTerms g
  let mut known := #[]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isConst then known := known.push (t.getArg! 1)
  let decided := known
  let asked (t : Lean.Expr) : Option Lean.Expr := t.find? fun e =>
    e.isAppOfArity ``Ref.nil 2 && !e.hasLooseBVars && !decided.contains e && all.any (·.getAppArgs.contains (e.getArg! 1))
  let mut nil? := asked (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if nil?.isSome then break
    if d.isImplementationDetail || !(← isProp d.type) then continue
    nil? := asked (← instantiateMVars d.type)
  let some nil := nil? | return false
  let saved ← saveState
  let some gs ← runOn g (← `(tactic| cases $(mkIdent `isNil):ident : $(← Lean.Elab.Term.exprToSyntax nil))) | return false
  let done ← gs.allM fun g => do
    let some g ← prepareOwned g wide | return true
    return (← finishOwned g) || (← splitOwned g wide (fuel - 1))
  unless done do saved.restore
  return done

-- Try direct facts and arithmetic before following permissions and frames.
-- Reserve case splits and unfolding for the conditions that stay open.
def closeCondition (tag : Name) : TacticM (List MVarId) := do
  failedSearches.set {}
  evalTactic (← `(tactic| try go_mem_defs))
  evalTactic (← `(tactic| try go_mem_naturals))
  evalTactic (← `(tactic| try go_mem_words))
  if (← getGoals).isEmpty then return []
  let g ← getMainGoal
  let success (route : Replay.Route) : TacticM (List MVarId) := do
    Replay.record tag route
    return []
  if let some plan ← Replay.beginGoal tag then
    if ← replay g plan.route then
      trace[goverify.replay] "replayed {tag}"
      return ← success plan.route
    trace[goverify.replay] "retrying {tag}"
  if ← closes g (← `(tactic| go_mem_fact)) then return ← success .fact
  if ← closes g (← `(tactic| go_mem_arith)) then return ← success .arith
  if (permission? (← instantiateMVars (← g.getType))).isSome then
    if ← closes g (← `(tactic| go_mem_access)) then return ← success .access
  let mut g := g
  if ← mentionsOwned g then
    if !aboutValues (← instantiateMVars (← g.getType)) then
      if ← closeOwned g then return ← success .search
    let some g' ← prepareOwned g false | return ← success .search
    if ← finishOwned g' then return ← success .search
    if ← splitOwned g' false then return ← success .search
    let some g' ← prepareOwned g' true | return ← success .search
    g := g'
    if ← finishOwned g then return ← success .search
    if ← splitOwned g true then return ← success .search
  lostValues.modify fun (known, _) => (known, false)
  let start ← saveState
  let mut left ← closeAll g
  -- More may be known here than where an earlier search failed.
  if !left.isEmpty && (← lostValues.get).2 then
    start.restore
    lostValues.set ({}, false)
    Replay.resetSteps
    left ← closeAll g
  if left.isEmpty then return ← success .search
  let folded ← saveState
  start.restore
  Replay.resetSteps
  if ← closeUnfolded g then return ← success .unfoldDefs
  folded.restore
  return left

-- One deadline covers normalization and every retry, including unfolding.
-- Leave room under the theorem limit for the named diagnostic.
elab "go_mem_close" : tactic => do
  let saved ← saveState
  let g ← getMainGoal
  let rest := (← getGoals).tail
  setGoals [g]
  let core ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - core.initHeartbeats
  let remaining := (core.maxHeartbeats - used) * 9 / 10
  let budget := goverify.goalHeartbeats.get (← getOptions)
  let perGoal := budget > 0 && (core.maxHeartbeats == 0 || budget * 1000 < remaining)
  let limit := if perGoal then used + budget * 1000
    else if core.maxHeartbeats == 0 then 0 else used + remaining
  let (left, stopped) ← tryCatchRuntimeEx
    (do return (← withTheReader Core.Context ({ · with maxHeartbeats := limit }) (closeCondition (← g.getTag)), false))
    fun ex => do
      unless ex.isMaxHeartbeat do throw ex
      saved.restore
      return ([g], true)
  if left.isEmpty then
    setGoals rest
    return
  let parts ← left.mapM fun part => part.withContext do
    return s!"\n  ⊢ {← Tactics.compact (← instantiateMVars (← part.getType)) 400}"
  saved.restore
  let tag ← g.getTag
  let name := if tag.isAnonymous || tag.hasMacroScopes then "" else s!" of {tag.eraseMacroScopes}"
  let note := if !stopped then ""
    else if perGoal then s!"\nGoal budget exhausted (heartbeat limit {budget}). Retry with a larger budget or omit --goal-budget."
    else "\nThe search reached its step limit. See `set_option maxHeartbeats`."
  throwError "go_mem_close: a part{name} stays open:{String.join parts}{note}"

-- `go_mem_step` closes the parts of the main goal it can and leaves the
-- others as goals.
elab "go_mem_step" : tactic => do
  let rest := (← getGoals).tail
  evalTactic (← `(tactic| try go_mem_defs))
  evalTactic (← `(tactic| try go_mem_naturals))
  evalTactic (← `(tactic| try go_mem_words))
  if (← getGoals).length == rest.length then return
  -- Many conditions need no facts about memory.
  if ← closes (← getMainGoal) (← `(tactic| first | go_mem_fact | go_mem_arith)) then
    setGoals rest
    return
  let g ← getMainGoal
  let open_ ← closeAll g
  setGoals (open_ ++ rest)

-- Stop on the first failure. Ordinary all_goals recovers and tries every
-- remaining goal, which is still useful in a handwritten proof.
elab "go_mem_finish" : tactic => do
  Tactic.withoutRecover (evalTactic (← `(tactic| all_goals go_mem_close)))

macro "go_mem_auto " prog:term : tactic => `(tactic| (
  go_mem_vcs $prog
  go_mem_finish))

end GV.Mem.Close

end
