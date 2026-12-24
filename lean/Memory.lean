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
open GV (Word Loc Ledger Shares Valid Expr eval safe claim)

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

-- A result the caller holds alone: nil, or a fresh object whose every
-- slot up to the capacity it holds in full.
def Slice.owned (w w' : World) (s : Slice α) : Prop :=
  s.nil = true ∨ (w.next ≤ s.id ∧ ∀ i, i < s.capacity → w'.full (s.at i))

-- A pointer the function holds alone: nil, or a fresh object it holds in full.
def Ref.owned (w w' : World) (p : Ref α) : Prop :=
  p.nil = true ∨ (w.next ≤ p.id ∧ ∀ i, w'.full (p.at i))

-- A result that keeps the backing of `s` from its offset, or is private.
def Slice.preserved (w w' : World) (s r : Slice α) : Prop :=
  (r.id = s.id ∧ r.offset = s.offset ∧ r.capacity = s.capacity) ∨ r.owned w w'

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
  | alloc {α} (init : World → Nat → Val) (k : Nat → Cmd α) : Cmd α
  | call {A B α} (id : Nat) (spec : Contract A B) (args : World → Expr A) (k : B → Cmd α) : Cmd α
  | loop {σ α} (n : Nat) (s : σ) (test inv : Nat → σ → World → Expr Bool)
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

def resume (n : Nat) (test inv : Nat → σ → World → Expr Bool) (m : Nat → σ → World → Expr Int)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : LoopResult σ α → Cmd α
  | .step s => .loop (n+1) s test inv m body exit
  | .stop s => exit s
  | .returned a => .ret (fun _ => .pure a)

-- Capture the initial length once. The hidden counter is a natural number
-- independent of any assignments to the Go range variables.
def rangeLoop (size : Nat) (s : σ) (inv : Nat → σ → World → Expr Bool)
    (body : Nat → σ → Cmd (LoopResult σ α)) (exit : σ → Cmd α) : Cmd α :=
  .loop 0 s (fun n _ _ => .pure (decide (n < size)))
    (fun n x w => GV.both (.pure (decide (n ≤ size))) (inv n x w))
    (fun n _ _ => .pure ((size : Int) - n)) body exit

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
  | alloc : Finishes o (w.alloc (init w)) (next w.next) k → Finishes o w (.alloc init next) k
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
      Finishes o w (p.body w a) (.halt (fun r w' =>
        claim (p.spec.post w a r w') ∧ Frame (p.spec.writes w a) w w' ∧ w'.valid)))

/-! ## Verification conditions -/

def Inv (i : Expr Bool) (m : Expr Int) := claim i ∧ safe m ∧ 0 ≤ eval m

-- `region` is the write region of the function being checked and `start`
-- its entry world. A store must stay in the region or in a fresh object,
-- and so must the region of a callee.
def InRegion (region : Loc → Prop) (start : World) (l : Loc) := region l ∨ start.next ≤ l.1

-- The permission of a `returns write` clause: the holder of `w'` has the
-- object of `p` in full, and the object is new since `w` or lies in the
-- region that the call was lent for writing. Nil gives access to nothing.
def Ref.granted (region : Loc → Prop) (w w' : World) (p : Ref α) : Prop :=
  ∀ l, p.region l → w'.full l ∧ InRegion region w l

def vc (o : Calls) (region : Loc → Prop) (start : World) {α : Type} :
    World → Cmd α → (α → World → Prop) → Prop
  | _, .reject, _ => False
  | w, .ret e, q => safe (e w) ∧ q (eval (e w)) w
  | w, .bind e k, q => safe (e w) ∧ vc o region start w (k (eval (e w))) q
  | w, .branch e y n, q => safe (e w) ∧
      (eval (e w) = true → vc o region start w y q) ∧ (eval (e w) = false → vc o region start w n q)
  | w, .store l v k, q => safe (l w) ∧ safe (v w) ∧ w.full (eval (l w)) ∧
      InRegion region start (eval (l w)) ∧ vc o region start (w.write (eval (l w)) (eval (v w))) k q
  | w, .alloc init k, q => vc o region start (w.alloc (init w)) (k w.next) q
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
    exact .alloc (ih w.next _ _ _ (frame_alloc (init w) hFrame) (valid_alloc (init w) hValid) next h)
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
        vc o (p.spec.writes w a) w w (p.body w a) (fun r w' => claim (p.spec.post w a r w')))) :
    TotalCorrect p := by
  intro w a o hValid hBorrow hDeps
  obtain ⟨hSafe, hBody⟩ := h w a o hValid hBorrow hDeps
  refine ⟨hSafe, fun hPre => ?_⟩
  refine sound o (p.spec.writes w a) w (p.body w a) _ _ w (Frame.refl _ w) hValid ?_ (hBody hPre)
  intro r w' hF hV hPost
  exact .done trivial ⟨hPost, hF.ofRegion, hV⟩

end GV.Mem

/-! ## Automation

`go_mem_quick` proves `TotalCorrect` for read-only programs with directed
steps only: no `grind` and no open-ended search. Goals it cannot close are
left open for an explicit proof. -/

namespace GV.Mem

theorem Frame.heap_object {region : Loc → Prop} {start w : World}
    (h : Frame (InRegion region start) start w) {id : Nat} (hId : id < start.next)
    (out : ∀ j, ¬ region (id, j)) (j : Nat) : w.heap (id, j) = start.heap (id, j) :=
  (h.2.2.2 (id, j) hId).2 (fun hIn => hIn.elim (out j) (fun hFresh => absurd hId (Nat.not_lt_of_le hFresh)))

theorem Frame.own_object {region : Loc → Prop} {start w : World}
    (h : Frame (InRegion region start) start w) {id : Nat} (hId : id < start.next)
    (j : Nat) : w.own (id, j) = start.own (id, j) :=
  (h.2.2.2 (id, j) hId).1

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

theorem Frame.heap_ref {region : Loc → Prop} {start w : World} {p : Ref α} {k : Nat}
    (h : Frame region start w) (hId : p.id < start.next) (hOut : ¬ region (p.at k)) :
    w.heap (p.at k) = start.heap (p.at k) :=
  (h.2.2.2 (p.at k) hId).2 hOut

theorem Frame.own_ref {region : Loc → Prop} {start w : World} {p : Ref α} {k : Nat}
    (h : Frame region start w) (hId : p.id < start.next) :
    w.own (p.at k) = start.own (p.at k) :=
  (h.2.2.2 (p.at k) hId).1

@[simp] theorem Ref.region_at {p : Ref α} {i : Nat} : Ref.region p (p.at i) ↔ p.nil = false := by
  simp [Ref.region, Ref.at]

-- A map borrow lends the map's one location, and a nil map needs none.
theorem Dict.reads_at {m : Dict κ α} {P : Loc → Prop}
    (h : ∀ l, Dict.region m l → P l) : m.nil = false → P m.at :=
  fun hn => h _ ⟨hn, rfl⟩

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
@[simp] theorem World.write_ledger (w : World) (l : Loc) (v : Val) :
    (w.write l v).ledger = w.ledger := rfl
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
    .pure ⟨id, 0, n.toNat, c.toNat, false, by refine ⟨?_, h3, fun h => nomatch h⟩; omega⟩ := by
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
end

-- append: the in-place and the growing case.
@[simp] theorem vc_dite {o : Calls} {region : Loc → Prop} {start w : World} {c : Prop} [Decidable c]
    {A : c → Cmd α} {B : ¬ c → Cmd α} {q : α → World → Prop} :
    vc o region start w (dite c A B) q ↔
      (∀ h : c, vc o region start w (A h) q) ∧ (∀ h : ¬ c, vc o region start w (B h) q) := by
  by_cases hc : c <;> simp [hc]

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
@[simp] theorem cells_apply (vs : List Val) (w : World) (i : Nat) : cells vs w i = vs.getD i .none := rfl

-- Locations of two pointers, or of a pointer and a new object. Two pointers
-- may name the same object, so an equation of identities stays.
theorem Ref.at_eq_iff {p : Ref α} {q : Ref β} {i j : Nat} :
    (p.at i = q.at j) = (p.id = q.id ∧ i = j) := by
  simp only [Ref.at, Prod.mk.injEq]
theorem Ref.same_self (p : Ref α) : p.same p = true := by
  cases h : p.nil <;> simp [Ref.same, h]
-- Comparing two pointers to objects compares the identities.
theorem Ref.id_eq {p q : Ref α} (h : p.same q = true) (hp : p.nil = false) : p.id = q.id := by
  simp_all [Ref.same]
theorem Ref.id_ne {p q : Ref α} (h : p.same q = false) (hp : p.nil = false)
    (hq : q.nil = false) : p.id ≠ q.id := by
  simp_all [Ref.same]
-- Equal pointers to an object are the same value.
theorem Ref.eq_of_same {p q : Ref α} (h : p.same q = true) (hn : p.nil = false ∨ q.nil = false) :
    p = q := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  rcases hn with hn | hn <;> simp_all [Ref.same]
theorem Ref.same_of_id_ne {p q : Ref α} (h : p.id ≠ q.id) (hn : p.nil = false ∨ q.nil = false) :
    p.same q = false := by
  rcases hn with hn | hn <;> simp [Ref.same, h, hn]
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

@[simp] theorem capacity_pos (l : GV.Ledger) (a : Loc) : 0 < l.capacity a ↔ True :=
  iff_true_intro (l.positive a)

-- A fresh object: the allocator holds each slot in full.
@[simp] theorem World.alloc_next (w : World) (init : Nat → Val) : (w.alloc init).next = w.next + 1 := rfl
@[simp] theorem World.alloc_ledger (w : World) (init : Nat → Val) : (w.alloc init).ledger = w.ledger := rfl
@[simp] theorem World.alloc_own (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).own l = if l.1 = w.next then w.ledger.capacity l else w.own l := rfl
@[simp] theorem World.alloc_heap (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).heap l = if l.1 = w.next then init l.2 else w.heap l := rfl
@[simp] theorem World.alloc_full (w : World) (init : Nat → Val) (l : Loc) :
    (w.alloc init).full l ↔ if l.1 = w.next then True else w.full l := by
  unfold World.full; split <;> simp_all [w.ledger.positive l]
@[simp] theorem zeros_apply [Mem α] (z : α) (w : World) (i : Nat) : zeros α z w i = Mem.enc z := rfl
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

theorem getD_view [Mem α] {w : World} {i : Nat} {x : α} (h : i < hi.toNat - lo.toNat) :
    ((eval (subslice s lo hi)).contents w).getD i x = Mem.dec (w.heap (s.at (lo.toNat + i))) := by
  rw [Slice.getD_contents (by rwa [subslice_size h0 h1 h2]), subslice_at h0 h1 h2]
end

-- A location in a slice's region is one of its positions.
theorem Slice.region_elim {s : Slice α} {lo hi : Int} {l : Loc} (h : Slice.region s lo hi l) :
    ∃ k, l = s.at k ∧ lo.toNat ≤ k ∧ k < hi.toNat := by
  obtain ⟨_, h1, h2, h3⟩ := h
  refine ⟨l.2 - s.offset, ?_, by omega, by omega⟩
  obtain ⟨a, b⟩ := l
  simp only at h1 h2 h3
  simp [Slice.at, h1]; omega

-- Positions of an existing slice keep their shares across a frame, and
-- their values outside its region.
theorem Frame.heap_at {region : Loc → Prop} {start w : World} {s : Slice α} {k : Nat}
    (h : Frame region start w) (hId : s.id < start.next) (hOut : ¬ region (s.at k)) :
    w.heap (s.at k) = start.heap (s.at k) :=
  (h.2.2.2 (s.at k) hId).2 hOut

theorem Frame.own_at {region : Loc → Prop} {start w : World} {s : Slice α} {k : Nat}
    (h : Frame region start w) (hId : s.id < start.next) :
    w.own (s.at k) = start.own (s.at k) :=
  (h.2.2.2 (s.at k) hId).1

theorem Frame.next_le {region : Loc → Prop} {start w : World} (h : Frame region start w) :
    start.next ≤ w.next := h.2.1

-- A frame keeps the shares of objects that existed at its start.
theorem Frame.keeps_own {region : Loc → Prop} {start w : World} {l : Loc}
    (h : Frame region start w) (hv : start.valid) (hs : 0 < start.own l) : 0 < w.own l := by
  rw [(h.2.2.2 l (World.held hv hs)).1]; exact hs

theorem Frame.keeps_full {region : Loc → Prop} {start w : World} {l : Loc}
    (h : Frame region start w) (hv : start.valid) (hs : start.full l) : w.full l := by
  have hKeep := (h.2.2.2 l (World.held hv hs.1)).1
  unfold World.full at *
  rw [hKeep, h.1]; exact hs

-- A nonempty slice with a read share belongs to an existing object.
theorem Slice.exists_of_share {s : Slice α} {w : World} (hValid : w.valid)
    (h : ∀ i, i < s.size → 0 < w.own (s.at i)) (hPos : 0 < s.size) : s.id < w.next :=
  World.held hValid (h 0 hPos)

-- A result the caller holds alone is nil and empty, or new: it starts at or
-- above the call's entry identity, the caller holds each of its slots and,
-- with any capacity, it exists in the exit world.
theorem Slice.owned_cases {w w' : World} {s : Slice α} (hv : w'.valid) (h : s.owned w w') :
    (s.nil = true ∧ s.size = 0 ∧ s.capacity = 0) ∨
      (w.next ≤ s.id ∧ (0 < s.capacity → s.id < w'.next) ∧
        (∀ i, i < s.capacity → w'.full (s.at i)) ∧ ∀ i, i < s.capacity → 0 < w'.own (s.at i)) := by
  rcases h with hn | ⟨hle, hfull⟩
  · have hc := s.fits.2.2 hn
    exact Or.inl ⟨hn, by have := s.fits.1; omega, hc⟩
  · exact Or.inr ⟨hle, fun hc => World.held hv (hfull 0 hc).1, hfull, fun i hi => (hfull i hi).1⟩

-- A position of an existing slice is not in a later allocation.
theorem Slice.at_ne_new {s : Slice α} {n : Nat} (h : s.id < n) (k i : Nat) :
    ((n, k) = s.at i) ↔ False := by
  simp only [Slice.at, Prod.mk.injEq, iff_false, not_and]
  intro h'
  omega

-- A result that keeps the backing of an argument with capacity, or that is
-- owned, is owned once the argument is: a call keeps the shares of every
-- existing object and allocates at or above its entry identity.
theorem Slice.owned_of_preserved {w₀ w₁ w₂ : World} {s r : Slice α} {region : Loc → Prop}
    (hs : s.owned w₀ w₁) (hp : Slice.preserved w₁ w₂ s r) (hn : w₀.next ≤ w₁.next)
    (hf : Frame region w₁ w₂) (hv : w₁.valid) (hc : 0 < r.capacity) : r.owned w₀ w₂ := by
  rcases hp with ⟨hId, hOff, hCap⟩ | hr
  · rcases hs with hNil | ⟨hle, hfull⟩
    · have := s.fits.2.2 hNil
      omega
    · have hAt : ∀ i, r.at i = s.at i := fun i => by simp only [Slice.at, hId, hOff]
      refine Or.inr ⟨hId ▸ hle, fun i hi => ?_⟩
      rw [hAt]
      exact Frame.keeps_full hf hv (hfull i (hCap ▸ hi))
  · rcases hr with hNil | ⟨hle, hfull⟩
    · exact Or.inl hNil
    · exact Or.inr ⟨Nat.le_trans hn hle, hfull⟩

-- An owned slice stays owned across a later call.
theorem Slice.owned_frame {w₀ w₁ w₂ : World} {s : Slice α} {region : Loc → Prop}
    (hs : s.owned w₀ w₁) (hf : Frame region w₁ w₂) (hv : w₁.valid) : s.owned w₀ w₂ := by
  rcases hs with hNil | ⟨hle, hfull⟩
  · exact Or.inl hNil
  · exact Or.inr ⟨hle, fun i hi => Frame.keeps_full hf hv (hfull i hi)⟩

-- An owned pointer that is not nil grants every slot of a new object.
theorem Ref.owned_full {w w' : World} {p : Ref α} {i : Nat} (h : p.owned w w')
    (hn : p.nil = false) : w'.full (p.at i) := by
  rcases h with hNil | ⟨_, hf⟩
  · rw [hNil] at hn; exact Bool.noConfusion hn
  · exact hf i

theorem Ref.owned_own {w w' : World} {p : Ref α} {i : Nat} (h : p.owned w w')
    (hn : p.nil = false) : 0 < w'.own (p.at i) :=
  (Ref.owned_full h hn).1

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
theorem Ref.owned_frame {w₀ w₁ w₂ : World} {p : Ref α} {region : Loc → Prop}
    (hs : p.owned w₀ w₁) (hf : Frame region w₁ w₂) (hv : w₁.valid) : p.owned w₀ w₂ := by
  rcases hs with hNil | ⟨hle, hfull⟩
  · exact Or.inl hNil
  · exact Or.inr ⟨hle, fun i => Frame.keeps_full hf hv (hfull i)⟩

theorem Ref.at_region {p : Ref α} (hn : p.nil = false) (i : Nat) : p.region (p.at i) :=
  ⟨hn, rfl⟩

theorem Ref.granted_full {region : Loc → Prop} {w w' : World} {p : Ref α} {i : Nat}
    (h : p.granted region w w') (hn : p.nil = false) : w'.full (p.at i) :=
  (h _ (Ref.at_region hn i)).1

theorem Ref.granted_own {region : Loc → Prop} {w w' : World} {p : Ref α} {i : Nat}
    (h : p.granted region w w') (hn : p.nil = false) : 0 < w'.own (p.at i) :=
  (Ref.granted_full h hn).1

-- What a call was lent lies in the caller's region, and so does its result.
theorem Ref.granted_region {r r' : Loc → Prop} {start w w' : World} {p : Ref α} {i : Nat}
    (h : p.granted r w w') (hn : p.nil = false) (le : start.next ≤ w.next)
    (sub : ∀ l, r l → InRegion r' start l) : InRegion r' start (p.at i) :=
  (h _ (Ref.at_region hn i)).2.elim (sub _) (fun hl => Or.inr (Nat.le_trans le hl))

-- A granted pointer stays granted across a later call.
theorem Ref.granted_frame {r r' : Loc → Prop} {w₀ w₁ w₂ : World} {p : Ref α}
    (h : p.granted r w₀ w₁) (hf : Frame r' w₁ w₂) (hv : w₁.valid) : p.granted r w₀ w₂ :=
  fun l hl => ⟨Frame.keeps_full hf hv (h l hl).1, (h l hl).2⟩

-- A result with a capacity other than its argument's does not keep the
-- argument's backing.
theorem Slice.preserved_owned {w w' : World} {s r : Slice α}
    (hp : Slice.preserved w w' s r) (hc : r.capacity ≠ s.capacity) : r.owned w w' :=
  hp.resolve_left fun h => hc h.2.2

-- Discharge `id < next` and `¬ region l` for a position of a slice.
macro "go_mem_outside" : tactic => `(tactic| first
  | omega
  | (try simp only [GV.Mem.InRegion, not_or, not_false_eq_true, or_false, true_and, and_true, Nat.not_le,
       GV.Mem.Ref.at_fst, false_or]
     try constructor
     all_goals first
       | omega
       | trivial
       -- simp discharges at reducible transparency, which does not unfold `¬`.
       | (apply Not.intro
          intro hr
          obtain ⟨_k, hk, hLo, hHi⟩ := GV.Mem.Slice.region_elim hr
          simp only [GV.Mem.Slice.at_eq_at] at hk
          omega)
       -- The last alternative of `first` runs with error recovery.
       | fail)
  | fail)

open Lean Meta Elab Tactic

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

elab "go_mem_inputs " prog:term " at " args:ident : tactic => withMainContext do
  let program ← Lean.Elab.Term.elabTerm prog none
  let names ← mkAppM ``Program.argNames #[program]
  let input ← getFVarId args
  replaceMainGoal [← nameInputs (← getMainGoal) input names]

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

-- Name each location of a slice region by its position.
elab "go_mem_regions" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut goal := g
  for d in (← getLCtx).decls.toList.filterMap id do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    let elim ← if t.isAppOfArity ``Slice.region 5 && (t.getArg! 4).isFVar then pure ``Slice.region_elim
      else if t.isAppOfArity ``Ref.region 3 && (t.getArg! 2).isFVar then pure ``Ref.region_elim
      else continue
    let (h, g') ← goal.note `place (← mkAppM elim #[.fvar d.fvarId])
    goal ← casesFacts g' h
  return goal

-- Split one union of regions, such as the footprint of `p` and `p.toks`.
elab "go_mem_region_or" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let isRegion (e : Lean.Expr) : Bool :=
    let e := e.consumeMData
    e.isAppOfArity ``Slice.region 5 || e.isAppOfArity ``Ref.region 3 || e.isAppOfArity ``Dict.region 4
  for d in (← getLCtx).decls.toList.filterMap id do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOfArity ``Or 2 && isRegion (t.getArg! 0) && isRegion (t.getArg! 1) do continue
    let subgoals ← g.cases d.fvarId
    replaceMainGoal (subgoals.map (·.mvarId)).toList
    return
  throwError "no union of regions"

-- Name each frame `frame`, record that worlds only grow along it, and
-- record that each nonempty slice with a share at the start exists.
elab "go_mem_frames" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let decls ← userDecls
  let mut goal := g
  let mut frames : Array Name := #[]
  for d in decls do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOfArity ``Frame 3 do continue
    let name := Name.mkSimple s!"frame{frames.size}"
    goal ← goal.rename d.fvarId name
    goal := (← goal.note `grows (← mkAppM ``Frame.next_le #[.fvar d.fvarId])).2
    frames := frames.push name
  if frames.isEmpty then throwError "no frame"
  replaceMainGoal [goal]
  -- A share in the valid entry world places the slice's object.
  withMainContext do
  let decls ← userDecls
  for v in decls do
    let vt := (← instantiateMVars v.type).consumeMData
    unless vt.isAppOfArity ``World.valid 1 do continue
    for s in decls do
      let st := (← instantiateMVars s.type).consumeMData
      let .forallE _ _ (.forallE _ lt _ _) _ := st | continue
      unless lt.isAppOfArity ``LT.lt 4 do continue
      let sz := lt.getArg! 3
      unless sz.isAppOfArity ``Slice.size 2 && !sz.hasLooseBVars do continue
      let pos ← mkFreshExprMVar (← mkAppM ``LT.lt #[mkNatLit 0, sz])
      let omegaTac ← `(tactic| omega)
      let solved ← try
          let rest ← Lean.Elab.Tactic.run pos.mvarId! (evalTactic omegaTac)
          pure rest.isEmpty
        catch _ => pure false
      unless solved do continue
      try
        let hId ← mkAppM ``Slice.exists_of_share #[.fvar v.fvarId, .fvar s.fvarId, pos]
        let g ← getMainGoal
        replaceMainGoal [(← g.note `exists hId).2]
      catch _ => continue
    -- The same for a pointer that is not nil.
    for s in decls do
      let st := (← instantiateMVars s.type).consumeMData
      let .forallE _ hn _ _ := st | continue
      unless hn.isAppOfArity ``Eq 3 && (hn.getArg! 1).isAppOfArity ``Ref.nil 2 do continue
      let some n ← decls.findM? (fun d => withReducible (isDefEq d.type hn)) | continue
      try
        let hId ← mkAppM ``Ref.exists_of_share #[.fvar v.fvarId, .fvar s.fvarId, .fvar n.fvarId]
        let g ← getMainGoal
        replaceMainGoal [(← g.note `exists hId).2]
      catch _ => continue
  let lemmas ← frames.foldlM (init := #[]) fun acc f => do
    let id := mkIdent f
    return acc.push (← `(Lean.Parser.Tactic.simpLemma| GV.Mem.Frame.heap_at $id:ident))
      |>.push (← `(Lean.Parser.Tactic.simpLemma| GV.Mem.Frame.own_at $id:ident))
      |>.push (← `(Lean.Parser.Tactic.simpLemma| GV.Mem.Frame.heap_ref $id:ident))
      |>.push (← `(Lean.Parser.Tactic.simpLemma| GV.Mem.Frame.own_ref $id:ident))
  evalTactic (← `(tactic| simp (disch := go_mem_outside) only [$lemmas,*] at *))

namespace Tactics
open Lean Meta Elab Tactic in
-- Apply a hypothesis whose conclusion matches the goal reducibly, and
-- close every premise with omega. No exfalso and no symmetry.
elab "go_apply_omega" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  for h in (← getLCtx).decls.toList.reverse.filterMap id do
    if h.isImplementationDetail then continue
    let t ← instantiateMVars h.type
    unless t.isForall do continue
    let saved ← saveState
    try
      let (_, _, concl) ← withReducible (forallMetaTelescopeReducing t)
      unless ← withReducible (isDefEq concl target) do
        saved.restore
        continue
      saved.restore
      let gs ← withReducible (g.apply (.fvar h.fvarId))
      setGoals gs
      for sub in gs do
        setGoals [sub]
        evalTactic (← `(tactic| omega))
      setGoals []
      return
    catch _ =>
      saved.restore
  throwError "go_apply_omega: no hypothesis applies"
-- Split conjunctions and introduce binders that appear literally in the
-- goal, without unfolding definitions.
partial def splitGoal (g : MVarId) : MetaM (List MVarId) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let [l, r] ← g.apply (mkConst ``And.intro) | return [g]
    return (← splitGoal l) ++ (← splitGoal r)
  if t.isForall then
    let (_, g) ← g.intro1
    return ← splitGoal g
  return [g]

elab "go_mem_split" : tactic => do
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← splitGoal g)
  setGoals out

-- Recover the descriptor returned by a nested borrow. Only use the
-- equality on a path where the receiver is known to be non-nil.
theorem returnedLoan {b : Bool} {a c : α} (h : b = true ∨ a = c) (hn : b = false) : a = c :=
  h.resolve_left (by simp [hn])

elab "go_mem_loans" : tactic => withMainContext do
  let decls ← userDecls
  let mut lemmas := #[]
  for d in decls do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOfArity ``Or 2 do continue
    let test := (t.getArg! 0).consumeMData
    unless test.isAppOfArity ``Eq 3 && (test.getArg! 1).isAppOfArity ``Ref.nil 2 do continue
    let nilFalse ← mkEq (test.getArg! 1) (mkConst ``Bool.false)
    let some hn ← decls.findM? (fun h => withReducible (isDefEq h.type nilFalse)) | continue
    let some eq ← observing? (mkAppM ``returnedLoan #[.fvar d.fvarId, .fvar hn.fvarId]) | continue
    let name ← mkFreshUserName `loan
    replaceMainGoal [(← (← getMainGoal).note name eq).2]
    let id := mkIdent name
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  if lemmas.isEmpty then failure
  withMainContext do evalTactic (← `(tactic| simp only [$lemmas,*] at *))

-- Rewrite the goal with every hypothesis that states a stored value, as
-- callee postconditions do: `Mem.dec (w.heap l) = e`.
elab "go_mem_values" : tactic => withMainContext do
  let mut lemmas : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for h in (← getLCtx).decls.toList.filterMap id do
    if h.isImplementationDetail then continue
    let t := (← instantiateMVars h.type).consumeMData
    unless t.isAppOfArity ``Eq 3 do continue
    let stored (e : Lean.Expr) := e.isAppOfArity ``Mem.dec 3 && (e.getArg! 2).isAppOfArity ``World.heap 2
    -- A destructured load states the stored value on the right.
    let reversed := !stored (t.getArg! 1) && stored (t.getArg! 2) && (t.getArg! 1).isAppOf ``Prod.mk
    unless stored (t.getArg! 1) || reversed do continue
    let lhs := if reversed then t.getArg! 2 else t.getArg! 1
    let rhs := if reversed then t.getArg! 1 else t.getArg! 2
    -- Skip an equation whose right side mentions its left side.
    if rhs.find? (· == lhs) |>.isSome then continue
    let name ← h.fvarId.getUserName
    let id := mkIdent (← if name.hasMacroScopes then do
      let fresh ← mkFreshUserName `value
      replaceMainGoal [← (← getMainGoal).rename h.fvarId fresh]
      pure fresh else pure name)
    lemmas := lemmas.push (← if reversed then `(Lean.Parser.Tactic.simpLemma| ← $id:ident)
      else `(Lean.Parser.Tactic.simpLemma| $id:ident))
  if lemmas.isEmpty then throwError "no stored values"
  withMainContext do evalTactic (← `(tactic| simp only [$lemmas,*]))

-- Replace each destructured load `(a, b, ...) = Mem.dec v` by its parts
-- everywhere, so field projections of the stored value reduce.
elab "go_mem_unpack" : tactic => withMainContext do
  let mut done := false
  for h in (← getLCtx).decls.toList.filterMap id do
    if h.isImplementationDetail then continue
    let t := (← instantiateMVars h.type).consumeMData
    unless t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``Prod.mk
      && (t.getArg! 2).isAppOfArity ``Mem.dec 3 do continue
    let fresh ← mkFreshUserName `unpacked
    replaceMainGoal [← (← getMainGoal).rename h.fvarId fresh]
    let id := mkIdent fresh
    -- Replace each component by its projection of the load, so facts
    -- about a component speak about the stored value.
    withMainContext do evalTactic (← `(tactic| (
      simp only [Prod.ext_iff, and_assoc] at $id:ident
      repeat (obtain ⟨_, $id:ident⟩ := $id:ident)
      try subst_vars)))
    done := true
  unless done do throwError "no destructured load"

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

-- Note each conjunct of a fact separately.
partial def noteConjuncts (g : MVarId) (p : Lean.Expr) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← inferType p)).consumeMData
  if t.isAppOfArity ``And 2 then
    let g ← noteConjuncts g (← mkAppM ``And.left #[p])
    noteConjuncts g (← mkAppM ``And.right #[p])
  else
    return (← g.note `inst p).2

-- Instantiate each bounded fact `∀ i, i < n → P i` at the indices of the
-- positions the target names, where `omega` shows the bound, and note the
-- conjuncts of `P k`.
elab "go_mem_instances" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let indices := (slicePositions target #[]).map (·.getArg! 2)
  if indices.isEmpty then throwError "no positions in the target"
  let mut goal ← getMainGoal
  for h in ← userDecls do
    let .forallE _ dom body _ := (← instantiateMVars h.type).consumeMData | continue
    unless dom.consumeMData.isConstOf ``Nat do continue
    for k in indices do
      let .forallE _ premise _ _ := body.instantiate1 k | continue
      if premise.hasLooseBVars then continue
      let bound ← mkFreshExprMVar premise
      let closed ← try
          let rest ← Lean.Elab.Tactic.run bound.mvarId! (evalTactic (← `(tactic| omega)))
          pure rest.isEmpty
        catch _ => pure false
      unless closed do continue
      goal ← noteConjuncts goal (mkApp2 (.fvar h.fvarId) k bound)
  replaceMainGoal [goal]

-- Simplify index conversions `(word i).toInt.toNat` in the facts that still
-- contain one, using the bound of a quantified index. Other facts keep
-- their form: closing steps match borrow facts as stated.
elab "go_mem_word_indices" : tactic => withMainContext do
  let mut names : Array Ident := #[]
  for h in ← userDecls do
    let t ← instantiateMVars h.type
    unless (t.find? fun e => e.isAppOfArity ``BitVec.toInt 2
      && (e.getArg! 1).isAppOfArity ``GV.word 1).isSome do continue
    let name ← h.fvarId.getUserName
    let id := mkIdent (← if name.hasMacroScopes then do
      let fresh ← mkFreshUserName `indexed
      replaceMainGoal [← (← getMainGoal).rename h.fvarId fresh]
      pure fresh else pure name)
    names := names.push id
  if names.isEmpty then throwError "no index conversions"
  withMainContext do evalTactic (← `(tactic|
    simp (config := { contextual := true }) (disch := omega) only [GV.signed_word,
      Int.bmod_eq_of_le, Int.toNat_natCast, Int.natCast_nonneg, true_and, and_true] at $names*))

-- Rewrite everywhere with each length a hypothesis fixes to a numeral.
elab "go_mem_sizes" : tactic => withMainContext do
  let mut lemmas : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for h in ← userDecls do
    let t := (← instantiateMVars h.type).consumeMData
    unless t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Slice.size 2
      && (t.getArg! 2).nat?.isSome do continue
    let name ← h.fvarId.getUserName
    let id := mkIdent (← if name.hasMacroScopes then do
      let fresh ← mkFreshUserName `size
      replaceMainGoal [← (← getMainGoal).rename h.fvarId fresh]
      pure fresh else pure name)
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  if lemmas.isEmpty then throwError "no numeral lengths"
  withMainContext do evalTactic (← `(tactic| simp only [$lemmas,*] at *))

-- Two different stored values place their reads at different positions:
-- from `¬ f (s.at i) = c` and `f (s.at j) = c` record `i ≠ j`.
elab "go_mem_distinct" : tactic => withMainContext do
  let positions (e : Lean.Expr) : Array Lean.Expr := slicePositions e #[]
  let named (d : LocalDecl) : TacticM Ident := do
    if d.userName.hasMacroScopes then
      let fresh ← mkFreshUserName `stored
      replaceMainGoal [← (← getMainGoal).rename d.fvarId fresh]
      pure (mkIdent fresh)
    else pure (mkIdent d.userName)
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  let mut added := false
  for hn in decls do
    let tn := (← instantiateMVars hn.type).consumeMData
    unless tn.isAppOfArity ``Not 1 && (tn.getArg! 0).isAppOfArity ``Eq 3 do continue
    let eqn := tn.getArg! 0
    for hp in decls do
      let tp := (← instantiateMVars hp.type).consumeMData
      unless tp.isAppOfArity ``Eq 3 do continue
      -- The constant can be spelled through a type abbreviation.
      unless ← withReducible (isDefEq (tp.getArg! 2) (eqn.getArg! 2)) do continue
      for a in positions (eqn.getArg! 1) do
        for b in positions (tp.getArg! 1) do
          unless a.getArg! 1 == b.getArg! 1 && a.getArg! 2 != b.getArg! 2 do continue
          let nId ← named hn
          let pId ← named hp
          let ok ← withMainContext do
            let i ← Lean.Elab.Term.exprToSyntax (a.getArg! 2)
            let j ← Lean.Elab.Term.exprToSyntax (b.getArg! 2)
            try
              evalTactic (← `(tactic| have : $i ≠ $j := by
                intro h; apply $nId:ident; rw [h]; exact $pId:ident))
              pure true
            catch _ => pure false
          if ok then added := true
  unless added do throwError "no distinct positions"

-- State `s.fits` for every slice whose size occurs in scope.
elab "go_mem_bounds" : tactic => liftMetaTactic1 fun g => g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  let grows ← IO.mkRef ({} : Lean.ExprSet)
  let collect (e : Lean.Expr) := e.forEach fun t => do
    if t.isAppOfArity ``Slice.size 2 && !t.hasLooseBVars then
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


-- Use a folded ownership fact where one of its cases is impossible, without
-- multiplying goals. A preserved result `Slice.preserved w w' s r` whose
-- kept case contradicts a known length is owned. An owned result
-- `Slice.owned w w' s` whose empty case contradicts a known length is new:
-- it lies at or above `w.next`, exists in `w'` and the caller holds each of
-- its slots, so conditions on later allocations reduce. When both cases stay
-- possible, the fact stays folded for the lemmas `Slice.owned_of_preserved`
-- and `Slice.owned_frame`.
elab "go_mem_owned" : tactic => withMainContext do
  let decls ← userDecls
  -- Facts that an earlier step derived from an owned slice.
  let derived (s : Lean.Expr) : MetaM Bool := decls.anyM fun h => do
    let t := (← instantiateMVars h.type).consumeMData
    return (t.isAppOfArity ``LE.le 4 && (t.getArg! 3).consumeMData.isAppOfArity ``Slice.id 2
        && (t.getArg! 3).consumeMData.getArg! 1 == s)
      || (t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Slice.nil 2
        && (t.getArg! 1).getArg! 1 == s)
  let contradiction ← `(tactic| (
    exfalso
    try simp (disch := omega) only [GV.Automation.wordInj, GV.Automation.wordLit, GV.Automation.wordAddLit,
      GV.Mem.Slice.default_capacity, GV.Mem.Slice.default_size, GV.Mem.Slice.default_nil,
      GV.Mem.Slice.default_offset] at *
    omega))
  for d in decls do
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Slice.preserved 5 then
      let r := t.getArg! 4
      let s := t.getArg! 3
      let saved ← saveState
      let ok ← withMainContext do
        let rs ← Lean.Elab.Term.exprToSyntax r
        let ss ← Lean.Elab.Term.exprToSyntax s
        try
          evalTactic (← `(tactic| have : GV.Mem.Slice.capacity $rs ≠ GV.Mem.Slice.capacity $ss := by
            intro same; $contradiction:tactic))
          pure true
        catch _ => pure false
      unless ok do
        saved.restore
        continue
      let rest := (← getUnsolvedGoals).drop 1
      let owned ← withMainContext do
        let some hne := (← getLCtx).lastDecl | throwError "go_mem_owned: missing fact"
        mkAppM ``Slice.preserved_owned #[.fvar d.fvarId, .fvar hne.fvarId]
      let g ← getMainGoal
      let (_, g) ← g.note (← mkFreshUserName `owned) owned
      setGoals ((← g.clear d.fvarId) :: rest)
      return
    unless t.isAppOfArity ``Slice.owned 4 do continue
    let slice := t.getArg! 3
    if ← derived slice then continue
    for v in decls do
      unless (← instantiateMVars v.type).consumeMData.isAppOfArity ``World.valid 1 do continue
      let some proof ← observing? (mkAppM ``Slice.owned_cases #[.fvar v.fvarId, .fvar d.fvarId])
        | continue
      let saved ← saveState
      let sliceStx ← Lean.Elab.Term.exprToSyntax slice
      let cases := mkIdent (← mkFreshUserName `cases)
      let rest := (← getUnsolvedGoals).drop 1
      let (_, g) ← (← getMainGoal).note cases.getId proof
      setGoals [g]
      evalTactic (← `(tactic| rcases $cases:ident with ⟨_, _, _⟩ | ⟨_, held, _, _⟩))
      let [empty, new] ← getUnsolvedGoals | throwError "go_mem_owned: unexpected cases"
      setGoals [empty]
      evalTactic (← `(tactic| try $contradiction:tactic))
      let empty ← getUnsolvedGoals
      setGoals [new]
      evalTactic (← `(tactic| try $contradiction:tactic))
      let new ← getUnsolvedGoals
      if !empty.isEmpty && !new.isEmpty then
        saved.restore
        break
      setGoals new
      unless new.isEmpty do
        evalTactic (← `(tactic| try (
          have capacity : 0 < GV.Mem.Slice.capacity $sliceStx := by omega
          have held := held capacity
          simp only [Nat.ne_of_lt held, (Nat.ne_of_lt held).symm, GV.Mem.Slice.at_ne_new held,
            ite_false, ↓reduceIte] at *)))
      setGoals (empty ++ (← getUnsolvedGoals) ++ rest)
      return
  throwError "no ownership fact with an impossible case"

-- Revert the latest natural index `i` with a bound `i < n` on natural
-- numbers, as the heap model states loop positions.
elab "go_mem_revert_index" : tactic => liftMetaTactic1 fun g => g.withContext do
  for h in (← getLCtx).decls.toList.reverse.filterMap id do
    if h.isImplementationDetail then continue
    let t := (← instantiateMVars h.type).consumeMData
    unless t.isAppOfArity ``LT.lt 4 do continue
    unless (t.getArg! 0).consumeMData.isConstOf ``Nat do continue
    let x := (t.getArg! 2).consumeMData
    unless x.isFVar do continue
    let (_, goal) ← g.revert #[x.fvarId!]
    return goal
  failure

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

open GV in

-- `go_mem_quick` runs `go_mem_prepare` and then `go_mem_finish`. To work
-- on an open proof step by step, run `go_mem_prepare program` alone, inspect
-- the goals and try a single closing step on them.
set_option hygiene false in
macro "go_mem_prepare " prog:term : tactic => `(tactic| (
  apply GV.Mem.total
  intro world args o valid access deps
  simp only [$prog:term, GV.Mem.rangeLoop, GV.Mem.Cmd.join, GV.Mem.vc, GV.Mem.Inv, GV.Mem.Contract.borrow, GV.Mem.Ref.get,
    GV.Mem.appendCmd, GV.Mem.vc_dite,
    or_false, or_imp, forall_and] at access deps ⊢
  try simp only [deps, true_and, and_true]
  clear deps
  try simp only [go_helpers, GV.claim_both]
  go_mem_shares access
  clear access
  simp [GV.claim, GV.safe, GV.eval, -Prod.forall, GV.lift1, GV.lift2, GV.safe_both, GV.eval_both,
    GV.safe_either, GV.eval_either, GV.Mem.read, GV.Mem.elements, GV.indices, GV.every,
    GV.range, GV.between, GV.integers, GV.naturals, GV.span, GV.items, GV.members, GV.seqAt, GV.seqSlice, GV.seqWith, GV.Mem.contents,
    GV.Mem.dictContents, GV.Mem.Slice.same, GV.SetOf.subset, GV.MultisetOf.subset, GV.DictOf.getOr,
    GV.Mem.element, GV.Mem.InRegion, GV.Mem.Mem.dec_enc, GV.Mem.loadField, GV.Mem.load,
    GV.Mem.Ref.slot, GV.Mem.Ref.get, GV.Mem.loadAll, GV.Mem.lookup, GV.Mem.Dict.length,
    GV.Mem.Dict.slot, GV.Mem.Dict.region, GV.concat, GV.byteAt,
    GV.Mem.appendCmd,
    GV.Automation.maxSigned, GV.Automation.minSigned, GV.Automation.toNatMax]
  go_mem_split
  -- Ownership stays folded in hypotheses, so a call result costs one line
  -- until a step needs a case. A target states what to prove.
  all_goals try with_reducible assumption
  all_goals try (simp only [GV.Mem.Slice.owned, GV.Mem.Slice.preserved]; try simp [-Prod.forall])
  -- A loop carries the written view; its invariant says it is the input.
  all_goals try (repeat go_mem_region_or)
  all_goals try go_mem_regions
  -- Substitute returned records before splitting them into separate fields.
  -- Keep assumption checks at reducible transparency. Unfolding heap terms
  -- to compare unrelated hypotheses can exhaust recursion on growing slices.
  all_goals try subst_vars
  all_goals try with_reducible assumption
  all_goals try exact refShare ‹_› _
  -- Keep the tuple intact through simplification and region splitting.
  all_goals try go_mem_inputs $prog:term at args
  all_goals try go_mem_cases
  all_goals try subst_vars
  all_goals go_mem_bounds
  -- Contextual: a quantified hypothesis `∀ i, i < s.size → ...` bounds the index
  -- that its reads convert through `word`.
  all_goals try simp (config := { contextual := true }) (disch := omega) only [GV.signed_word,
    Int.bmod_eq_of_le, Int.toNat_natCast, Int.natCast_nonneg, true_and, and_true] at *
  -- A length compared with a literal or with another length plus a literal.
  all_goals try simp (disch := omega) only [GV.Automation.wordInj, GV.Automation.wordLit,
    GV.Automation.wordAddLit] at *
  all_goals try go_mem_sizes
  all_goals try simp (disch := omega) only [GV.Mem.freshSlice_id, GV.Mem.freshSlice_offset,
    GV.Mem.freshSlice_size, GV.Mem.freshSlice_capacity, GV.Mem.freshSlice_nil,
    GV.Mem.freshSlice_at, GV.Mem.word_toInt_toNat, GV.Mem.natCast_add_one_toNat,
    GV.Mem.natCast_succ_pred_toNat, GV.Mem.word_succ] at *
  all_goals try simp only [GV.Mem.capacity_pos, GV.Mem.World.alloc_full, GV.Mem.World.alloc_own,
    GV.Mem.World.alloc_heap, ite_true, ↓reduceIte, not_true_eq_false, false_implies, implies_true,
    Nat.le_refl, Nat.lt_irrefl, and_true, true_and, or_true, true_or, GV.Mem.zeros_apply,
    GV.Mem.Mem.dec_enc] at *
  -- Use an ownership fact where a known length rules out one of its cases.
  all_goals try (repeat' go_mem_owned)
  -- A subslice that a definition receives brings its bounds in only here.
  all_goals try simp (disch := omega) only [Nat.zero_add, Nat.sub_zero, GV.Automation.toNatMax,
    Int.toNat_natCast, GV.Mem.natCast_add_one_toNat, GV.Mem.subslice_at, GV.Mem.subslice_size,
    GV.Mem.subslice_capacity, GV.Mem.subslice_id, GV.Mem.Slice.region_view, GV.eval,
    BitVec.reduceToInt, Int.reduceToNat, Nat.reduceAdd, Nat.add_zero, GV.Mem.Slice.at_eq_at,
    Nat.reduceEqDiff, ite_true, ite_false, ↓reduceIte, GV.Mem.Mem.dec_enc,
    GV.Mem.Slice.region_at, GV.Mem.Slice.at_fst] at *
  all_goals try go_mem_frames
  all_goals try (subst_vars; with_reducible assumption)
  all_goals try (
    go_mem_frame
    simp (disch := assumption) only [GV.Mem.Slice.at,
      GV.Mem.Frame.heap_object frame (out := fun _ h => h), GV.Mem.Frame.own_object frame] at *
    clear frame)
  -- Splitting can bring new counter bounds into scope.
  all_goals try simp (disch := omega) only [GV.signed_word, Int.bmod_eq_of_le] at *
  all_goals try go_mem_word_indices
  all_goals try with_reducible assumption
  all_goals try go_mem_distinct
  all_goals try go_mem_unpack
  all_goals try go_mem_distinct))

-- Try each directed closing step on every goal and leave the rest open.
set_option hygiene false in
macro "go_mem_finish" : tactic => `(tactic| (
  all_goals first
    | (go_mem_loans; first | done | assumption | omega | go_apply_omega)
    | omega
    | go_apply_omega
    -- Instantiate the spare slot from the borrow, then match the goal
    -- reducibly: unfolding unrelated goals can exhaust recursion.
    | (have spare := GV.Mem.Slice.spare view; with_reducible exact spare ‹_›)
    | (have spare := fun room => (GV.Mem.Slice.spare view room).1; with_reducible exact spare ‹_›)
    | (refine ⟨_, ?_, rfl⟩; omega)
    | (refine ⟨_, ?_, ‹_›⟩; omega)
    | (go_revert_index
       first
       | with_reducible apply GV.Automation.extendedCounter
       | with_reducible apply GV.Automation.extendedCounterMax
       all_goals first | omega | (simp only [Int.toNat_natCast]; omega) | (intro j hj; go_instantiate; omega))
    | (go_mem_revert_index
       with_reducible apply GV.Automation.extendedCounterNatMax
       all_goals first | omega | (intro j hj; go_instantiate; omega))
    -- The bound admits only the first position.
    | (go_mem_revert_index
       intro i hi
       obtain rfl : i = 0 := by omega
       first | omega | with_reducible assumption)
    | (apply GV.Automation.indexPredicate; refine ⟨_, ?_, ‹_›⟩; omega)
    | (apply GV.Automation.indexPredicate; refine ⟨_, ?_, rfl⟩; omega)
    -- A read after stores decodes one of the stored values: split on
    -- which store wrote the position.
    | (exact refShare ‹_› _)
    | (intro _ _; exact refShare ‹_› _)
    | (exact GV.Mem.Dict.nil_or mapShare)
    | (exact mapShare ‹_›)
    | (exact Or.inr (mapShare ‹_›).1)
    -- A fact about the largest word follows by evaluating it.
    | (refine Classical.byCases (fun h => Or.inr ?_) Or.inl; subst h; first | rfl | decide)
    | (left; assumption)
    | exact (Classical.em _).symm
    | exact Classical.em _
    -- A branch on `len(xs) == 0` leaves a word inequality.
    | (have := GV.Mem.word_ne_zero_pos ‹¬GV.word _ = 0#64›
       first | omega | exact share _ (by omega) | exact whole _ (by omega))
    | bv_omega
    | (right; apply BitVec.eq_of_toInt_eq; simp only [GV.Mem.size_signed]; omega)
    | (right; assumption)
    | (congr 1; simp only [decide_eq_decide]; omega)
    | (simp (disch := omega) only [Int.toNat_natCast, GV.Mem.word_pred]; done)
    -- A lookup after a store finds the stored entry first.
    | (simp (disch := assumption) only [GV.Mem.Dict.entries_update, List.find?_cons, beq_self_eq_true,
        ↓reduceIte, cond_true]; done)
    | (simp (disch := assumption) only [GV.Mem.Dict.entries_update, List.find?_cons, beq_self_eq_true,
        ↓reduceIte, cond_true]
       split
       all_goals first | (left; rfl) | (right; rfl))
    | (exact refWhole ‹_› _)
    | (exact GV.Mem.Frame.keeps_own ‹_› valid (refShare ‹_› _))
    | (exact GV.Mem.Frame.keeps_full ‹_› valid (refWhole ‹_› _))
    -- A value after calls: rewrite with the callees' postconditions.
    | (go_mem_values; done)
    -- Ownership passes through a call that keeps an owned argument's
    -- backing or returns a new result, and through later calls.
    | (refine GV.Mem.Slice.owned_of_preserved (hp := ‹_›) ?_ ?_ ‹_› ?_ (by omega)
       -- The argument is owned, or allocated after the start.
       · first
           | with_reducible assumption
           | (simp [GV.Mem.Slice.owned, GV.Mem.freshSlice_id, GV.Mem.freshSlice_capacity,
               GV.Mem.freshSlice_at, GV.Mem.World.alloc_full]; done)
       · first
           | (apply GV.Mem.Frame.next_le; assumption)
           | (simp [GV.Mem.World.write, GV.Mem.World.alloc]; done)
       · repeat first | assumption | apply GV.Mem.valid_write | apply GV.Mem.valid_alloc)
    | (exact GV.Mem.Slice.owned_frame ‹_› ‹_› ‹_›)
    | (apply GV.Mem.Frame.next_le; assumption)
    -- A new result's facts, as an owned target with a known non-nil slice states them.
    | (refine ⟨?_, ?_⟩ <;> with_reducible assumption)
    -- A bounded fact at a position the goal names.
    | (go_mem_instances
       try simp only [Int.natCast_zero, Int.le_refl, Int.reduceLE, Int.reduceLT, ↓reduceIte,
         GV.Mem.Mem.dec_enc] at *
       first | with_reducible assumption | omega)
    -- An allocated buffer keeps its shares across a call, including after stores.
    | (refine GV.Mem.Frame.keeps_full ‹_› ?_ ?_
       · repeat first | assumption | apply GV.Mem.valid_write | apply GV.Mem.valid_alloc
       · simp)
    | (refine GV.Mem.Frame.keeps_own ‹_› ?_ ?_
       · repeat first | assumption | apply GV.Mem.valid_write | apply GV.Mem.valid_alloc
       · simp)
    | (exact GV.Mem.Frame.keeps_full ‹_› valid (whole _ (by omega)))
    | (exact GV.Mem.Frame.keeps_own ‹_› valid (share _ (by omega)))
    -- A call that writes nothing keeps an element that the caller may read.
    | (rw [GV.Mem.Frame.dec_held ‹_› valid (share _ (by omega)) (fun h => h)]
       with_reducible assumption)
    -- Bounded: splitting an `if` on a decidable equation can repeat.
    | ((try split) <;> (try split) <;> (try split) <;> (try split)
       all_goals try simp only [GV.Mem.Mem.dec_enc]
       all_goals first
         | omega
         | rfl
         | go_apply_omega
         | (exact BitVec.eq_of_toInt_eq (by simp; omega))
         | (left; exact BitVec.eq_of_toInt_eq (by simp; omega))
         | (left; apply BitVec.eq_of_toInt_eq; simp only [BitVec.reduceToInt]; omega)
         -- Not `trivial`: its `decide` can recurse without bound.
         | (right; exact True.intro)
         | (right; rfl)
         | (left; omega)
         | (right; omega))
    | skip
))

macro "go_mem_quick " prog:term : tactic => `(tactic| (
  go_mem_prepare $prog
  go_mem_finish))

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

namespace GV.Mem.Vcs

theorem region_default {α} [Inhabited α] {lo hi : Int} {l : Loc} : (default : Slice α).region lo hi l ↔ False := by
  simp [Slice.region]

/-! Named verification conditions, without simplification.

`go_mem_vcs program` walks the body one command at a time. It unfolds `vc`
once per command, splits the resulting conjunction and tags each obligation
by the command that raises it: a call to `Push` gives `Push1.args`,
`Push1.borrow`, `Push1.pre`, ... and the hypotheses of its continuation are
`Push1` (the result), `Push1_world`, `Push1_post`, `Push1_frame` and
`Push1_valid`. Values bound by the program are named after their Go
variables, with a defining equation. -/

abbrev VcM := StateRefT (Std.HashMap String Nat) TacticM

attribute [go_mem_norm_simp]
  GV.claim GV.safe GV.eval GV.lift1 GV.lift2 GV.safe_both GV.eval_both GV.claim_both
  GV.safe_either GV.eval_either GV.Mem.Contract.borrow GV.Mem.Mem.dec_enc Bool.and_eq_true
  decide_eq_true_eq beq_iff_eq true_and and_true implies_true true_implies forall_const
  or_false false_or GV.Mem.read GV.Mem.Slice.default_size GV.Mem.Slice.default_capacity
  GV.Mem.Slice.default_nil GV.Mem.Slice.default_offset GV.Mem.Vcs.region_default false_implies
  Int.toNat_zero Bool.not_eq_false' Bool.not_not ge_iff_le gt_iff_lt Int.ofNat_eq_coe
  Int.toNat_natCast GV.word_zero GV.word_one BitVec.toInt_zero GV.Mem.element GV.Mem.elements
  GV.indices GV.every GV.range GV.between GV.integers GV.naturals GV.span GV.items GV.members GV.seqAt GV.seqSlice GV.seqWith
  GV.Mem.contents GV.Mem.dictContents GV.Mem.Slice.same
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
  Bool.or_eq_true Bool.not_eq_true' decide_eq_false_iff_not
  GV.Mem.loadField GV.Mem.load GV.Mem.Ref.slot GV.Mem.Ref.get GV.Mem.loadAll GV.Mem.lookup
  ite_true ite_false Bool.false_eq_true GV.Mem.checkRegion GV.Mem.safe_subslice
  GV.Mem.safe_freshSlice GV.Mem.safe_appendCheck GV.concat GV.byteAt GV.byteSlice
  GV.Mem.Dict.slot GV.Mem.Dict.length Bool.or_eq_false_iff GV.Mem.Ref.new_nil

-- The simplification of the expression layer: evaluate `safe`, `eval`
-- and `claim` and unfold the program and callee contracts. No arithmetic
-- and no search.
def normTactic (prog : Term) (locs : Array Ident) : TacticM (TSyntax `tactic) := do
  if locs.isEmpty then
    `(tactic| simp only [$prog:term, go_helpers, go_mem_norm_simp, BitVec.reduceToInt, Int.reduceToNat, ↓reduceIte])
  else
    let hs : Array Term := locs.map fun i => ⟨i.raw⟩
    `(tactic| simp only [$prog:term, go_helpers, go_mem_norm_simp, GV.DictOf.eq_iff, GV.Mem.Dict.get_value, BitVec.reduceToInt, Int.reduceToNat, ↓reduceIte] at $hs*)

attribute [go_mem_lengths_simp]
  GV.signed_word GV.signed_ofInt Int.toNat_natCast Int.natCast_nonneg GV.Automation.wordInj GV.Automation.wordLit
  GV.Automation.wordAddLit Int.bmod_eq_of_le Int.toNat_zero GV.Automation.wordEqZero Nat.le_refl
  Nat.zero_le GV.Mem.freshSlice_size GV.Mem.freshSlice_capacity GV.Mem.freshSlice_nil
  GV.Mem.freshSlice_id GV.Mem.freshSlice_offset GV.Mem.Slice.extend_size
  GV.Mem.Slice.extend_capacity GV.Mem.Slice.extend_nil GV.Mem.Slice.extend_id
  GV.Mem.Slice.extend_offset GV.Mem.subslice_at GV.Mem.subslice_size GV.Mem.subslice_capacity
  GV.Mem.subslice_id GV.Mem.Slice.getD_contents GV.Mem.getD_view GV.low_natural false_and and_false exists_false not_false_eq_true GV.getD_take Nat.min_eq_left Nat.min_eq_right
  Nat.sub_zero Nat.zero_add not_true_eq_false Nat.not_lt_zero Nat.lt_irrefl
  not_false_eq_true false_implies implies_true forall_const true_or or_true true_and and_true

-- Words of naturals as naturals: `(word n).toInt` is `n` and a length
-- compared with a word literal is a natural equation. The discharger uses
-- the bounds in scope, such as the slice bounds `noteFits` adds.
def wordTactic (locs : Array Ident) : TacticM (TSyntax `tactic) := do
  if locs.isEmpty then
    `(tactic| simp (config := { contextual := true }) (disch := omega) only [go_mem_lengths_simp,
      Int.reduceToNat, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub])
  else
    let hs : Array Term := locs.map fun i => ⟨i.raw⟩
    `(tactic| simp (config := { contextual := true }) (disch := omega) only [go_mem_lengths_simp,
      Int.reduceToNat, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub] at $hs*)

-- State the bounds `Slice.fits` of each slice whose length appears in `es`,
-- once per slice, as `xs_fits` for a variable `xs`.
def noteFits (g : MVarId) (es : Array Lean.Expr) : MetaM MVarId := g.withContext do
  let slices ← IO.mkRef ({} : Lean.ExprSet)
  for e in es do
    (← instantiateMVars e).forEach fun t => do
      if t.isAppOfArity ``Slice.size 2 && !t.hasLooseBVars then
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

-- The name of a clause that states ownership of a result.
def clauseName (e : Lean.Expr) : MetaM (Option String) := do
  let e ← whnfR e
  unless e.isAppOfArity ``Expr.test 1 do return none
  let p := (e.getArg! 0).consumeMData
  if p.isAppOf ``Slice.owned then return some "owned"
  if p.isAppOf ``Slice.preserved then return some "preserved"
  return none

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

-- Tag the clauses of a goal `claim c`: `base` alone for one clause, else
-- `base1`, `base2`, ... and `owned` or `preserved` for an ownership clause.
def tagClauses (gs : List MVarId) (base : Name) (pfx : String) : MetaM Unit := do
  let mut i := 0
  for g in gs do
    i := i + 1
    let t := (← instantiateMVars (← g.getType)).headBeta
    let special ← if t.isAppOfArity ``GV.claim 1 then clauseName (t.getArg! 0) else pure none
    let part := match special with
      | some s => s
      | none => if gs.length == 1 then pfx else s!"{pfx}{i}"
    g.setTag (if base.isAnonymous then Name.mkSimple part else Name.mkStr base part)

-- Split a hypothesis `claim c` into one hypothesis per clause, named
-- `base_ens1`, ... and `base_owned` or `base_preserved`.
partial def splitClaimHyp (g : MVarId) (h : FVarId) (base : String) : MetaM MVarId := g.withContext do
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
    let t := (← instantiateMVars (← inferType p)).headBeta
    let special ← if t.isAppOfArity ``GV.claim 1 then clauseName (t.getArg! 0) else pure none
    let n := match special with
      | some s => s!"{base}_{s}"
      | none => s!"{base}_ens{i}"
    g := (← g.note (Name.mkSimple n) p).2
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

-- Name the value of a `let`: generalize it with its defining equation,
-- normalize the equation and substitute a cheap value.
def bindValue (prog : Term) (g : MVarId) (value : Lean.Expr) (name : String) : TacticM (Option MVarId) := do
  let arg : GeneralizeArg := { expr := value, xName? := some (Name.mkSimple name), hName? := some (Name.mkSimple s!"{name}_def") }
  let (fvars, g) ← g.generalize #[arg]
  let some g ← normHyps prog g #[s!"{name}_def"] | return none
  g.withContext do
    let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"{name}_def") | return some g
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isFVar && cheap (t.getArg! 1) then
      return some (← subst g d.fvarId)
    let _ := fvars
    return some g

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

-- Name the world after a store, with its defining equation.
def nameWorld (g : MVarId) (w : Lean.Expr) (name : String) : MetaM MVarId := do
  let arg : GeneralizeArg := { expr := w, xName? := some (Name.mkSimple name), hName? := some (Name.mkSimple s!"{name}_def") }
  return (← g.generalize #[arg]).2

mutual

-- Walk a goal `vc o region start w c q`.
partial def walk (prog : Term) (helpers : Array String) (loop : List String) (g : MVarId) :
    VcM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  unless t.isAppOfArity ``vc 7 do return ← post prog helpers loop g
  let args := t.getAppArgs
  let w := args[4]!
  let c ← revealCmd args[5]!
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
  if ctor == ``Cmd.alloc then
    -- Cmd.alloc {α} init k: continue in the allocated world.
    let init := c.getArg! 1
    let k := c.getArg! 2
    let w' ← mkAppM ``World.alloc #[w, mkApp init w]
    let next := (mkApp k (← mkAppM ``World.next #[w])).headBeta
    let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 w' |>.set! 5 next))
    return ← walk prog helpers loop g
  let g ← g.replaceTargetDefEq (← whnf (mkAppN t.getAppFn (args.set! 5 c)))
  match ctor with
  | ``Cmd.reject =>
    g.setTag `unreachable
    return [g]
  | ``Cmd.ret =>
    let (s, k) ← andSplit g
    tag s "return" "safe"
    return s :: (← post prog helpers loop k)
  | ``Cmd.bind =>
    -- Cmd.bind {σ α} e k
    let name ← unique (binderOf (c.getArg! 3) "value")
    let (s, k) ← andSplit g
    tag s name "safe"
    let kt := (← instantiateMVars (← k.getType)).headBeta
    let value := (kt.getArg! 5).appArg!
    let some k ← bindValue prog k value name | return [s]
    return s :: (← walk prog helpers loop k)
  | ``Cmd.branch =>
    let name ← next "if"
    let (s, rest) ← andSplit g
    tag s name "cond"
    let (yes, no) ← andSplit rest
    let (_, yes) ← introNamed yes name
    let (_, no) ← introNamed no name
    let yes ← normHyps prog yes #[name]
    let no ← normHyps prog no #[name]
    let ys ← match yes with | some g => walk prog helpers loop g | none => pure []
    let ns ← match no with | some g => walk prog helpers loop g | none => pure []
    return s :: (← under s!"{name}_then" ys) ++ (← under s!"{name}_else" ns)
  | ``Cmd.store =>
    let name ← next "store"
    let (l, rest) ← andSplit g
    let (v, rest) ← andSplit rest
    let (f, rest) ← andSplit rest
    let (r, k) ← andSplit rest
    tag l name "loc"; tag v name "value"; tag f name "share"; tag r name "region"
    let kt := (← instantiateMVars (← k.getType)).headBeta
    let k ← nameWorld k (kt.getArg! 4) s!"{name}_world"
    let some k ← normHyps prog k #[s!"{name}_world_def"] | return [l, v, f, r]
    return [l, v, f, r] ++ (← walk prog helpers loop k)
  | ``Cmd.call =>
    -- Cmd.call {A B α} id spec args k
    let id ← whnf (c.getArg! 3)
    let callee := match id.rawNatLit? <|> id.nat? with
      | some n => (helpers[n]?.map fun h => ident ((h.splitOn "/").getLast!)).getD "call"
      | none => "call"
    let name ← next callee
    let (a, rest) ← andSplit g
    let (m, rest) ← andSplit rest
    let (b, rest) ← andSplit rest
    let (p, rest) ← andSplit rest
    let (r, k) ← andSplit rest
    closeMeets m
    tag a name "args"; tag m name "meets"; tag r name "region"
    -- The callee's borrow: what it reads and what it writes.
    let bs ← match ← (try some <$> andSplit b catch _ => pure none) with
      | some (rd, wr) => do tag rd name "reads"; tag wr name "writes"; pure [rd, wr]
      | none => do tag b name "borrow"; pure [b]
    let pres ← splitClaim p
    tagClauses pres (Name.mkSimple name) "pre"
    let (_, k) ← introNamed k name
    let (_, k) ← introNamed k s!"{name}_world"
    let (hp, k) ← introNamed k s!"{name}_post"
    let (_, k) ← introNamed k s!"{name}_frame"
    let (_, k) ← introNamed k s!"{name}_valid"
    let k ← splitClaimHyp k hp name
    let posts ← k.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun (d : LocalDecl) =>
        let n := d.userName.toString
        if n.startsWith s!"{name}_" then some n else none
    let some k ← normHyps prog k posts.toArray | return [a, m] ++ bs ++ pres ++ [r]
    return [a, m] ++ bs ++ pres ++ [r] ++ (← walk prog helpers loop k)
  | ``Cmd.loop =>
    let name ← next "loop"
    let (i, step) ← andSplit g
    let inits ← splitInv i name "init"
    let mut step := step
    for part in ["index", "state", "world", "frame", "valid", "inv"] do
      step := (← introNamed step s!"{name}_{part}").2
    let invs ← step.withContext do
      let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"{name}_inv") | pure step
      splitInvHyp step d.fvarId s!"{name}_inv"
    let hyps ← invs.withContext do
      return (← getLCtx).decls.toList.filterMap (·) |>.filterMap fun (d : LocalDecl) =>
        let n := d.userName.toString
        if n.startsWith s!"{name}_inv" then some n else none
    let some step' ← normHyps prog invs hyps.toArray | return inits
    let (test, rest) ← andSplit step'
    tag test name "test"
    let (body, exit) ← andSplit rest
    let (_, body) ← introNamed body s!"{name}_continue"
    let (_, exit) ← introNamed exit s!"{name}_exit"
    let bs ← match ← normHyps prog body #[s!"{name}_continue"] with
      | some g => walk prog helpers (name :: loop) g
      | none => pure []
    let es ← match ← normHyps prog exit #[s!"{name}_exit"] with
      | some g => walk prog helpers loop g
      | none => pure []
    return inits ++ test :: bs ++ es
  | _ =>
    tag g "vc" "open"
    return [g]

-- A goal after a return: the postcondition, a loop step or the
-- continuation after a loop.
partial def post (prog : Term) (helpers : Array String) (loop : List String) (g : MVarId) :
    VcM (List MVarId) := g.withContext do
  let mut t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  let mut g := g
  -- A loop body returns a `LoopResult`; select its case. A result named by
  -- the program is substituted through its defining equation first.
  if let some name := t.getAppFn.constName? then
    if let some info ← getMatcherInfo? name then
      let d := t.getArg! info.getFirstDiscrPos
      if d.isFVar then
        if let some h ← (← getLCtx).findDeclM? fun h => do
            let ht := (← instantiateMVars h.type).consumeMData
            return if ht.isAppOfArity ``Eq 3 && ht.getArg! 2 == d then some h else none then
          g ← subst g h.fvarId
          t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  -- `reduceMatcher?` unfolds a discriminant only reducibly; evaluate it first.
  if let some name := t.getAppFn.constName? then
    if let some info ← getMatcherInfo? name then
      let pos := info.getFirstDiscrPos
      let d ← g.withContext (whnf (t.getArg! pos))
      t := mkAppN t.getAppFn (t.getAppArgs.set! pos d)
  if let some r ← g.withContext (reduceMatcher? t) then
    t := r.headBeta
  let g' ← g.replaceTargetDefEq t
  finish prog helpers loop g' t

-- Dispatch a goal after a return by its form.
partial def finish (prog : Term) (helpers : Array String) (loop : List String) (g : MVarId)
    (t : Lean.Expr) : VcM (List MVarId) := g.withContext do
  let t := t.consumeMData.headBeta.consumeMData
  -- After a loop stops, the program continues in the enclosing loop.
  if t.isAppOfArity ``vc 7 then return ← walk prog helpers loop.tail g
  if t.isAppOfArity ``GV.claim 1 then
    let gs ← splitClaim g
    tagClauses gs .anonymous "ensures"
    return gs
  let t' := t.consumeMData
  if t'.isAppOfArity ``And 2 && (t'.getArg! 0).consumeMData.headBeta.isAppOf ``Inv then
    let name := loop.headD "loop"
    let (i, d) ← andSplit g
    tag d name "decreases"
    return (← splitInv i name "inv") ++ [d]
  g.setTag `post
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

open GV.Mem.Vcs in
-- `go_mem_vcs program` states one tagged goal per verification condition.
elab "go_mem_vcs " prog:term : tactic => do
  evalTactic (← `(tactic| apply GV.Mem.total))
  withMainContext do
    let (fvars, g) ← (← getMainGoal).introN 6 [`world, `args, `o, `valid, `access, `deps]
    let program ← Lean.Elab.Term.elabTerm prog none
    let names ← mkAppM ``Program.argNames #[program]
    replaceMainGoal [← nameInputs g fvars[1]! names]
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
    -- Each callee's interpretation, by name.
    setGoals [g]
    evalTactic (← `(tactic| simp only [$prog:term, and_true] at $(mkIdent `deps):ident))
    let g ← getMainGoal
    let g ← g.withContext do
      let some d := (← getLCtx).findFromUserName? `deps | pure g
      casesFacts g d.fvarId
    let some g ← normHyps prog g #["access"] | return
    -- The borrow says what the function may read and what it may write.
    let g ← g.withContext do
      let some d := (← getLCtx).findFromUserName? `access | pure g
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``And 2 do
        -- One part was trivial: name the other by what it grants.
        let writes ← forallTelescope ty fun _ b => pure (b.isAppOf ``World.full)
        return ← g.rename d.fvarId (if writes then `writes else `reads)
      let gs ← g.cases d.fvarId
      let some sub := gs[0]? | return g
      let g := sub.mvarId
      let fs := sub.fields
      let g ← g.withContext do g.rename fs[0]!.fvarId! `reads
      g.withContext do g.rename fs[1]!.fvarId! `writes
    let (s, rest) ← andSplit g
    s.setTag `requires_safe
    let (_, rest) ← introNamed rest "requires"
    let some rest ← normHyps prog rest #["requires"] | setGoals [s]
    let gs ← (walk prog helpers [] rest).run' {}
    -- Each condition once, without its hypotheses.
    let mut out := #[]
    for g in s :: gs do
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

namespace GV.Mem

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
  · have := s.fits.2.2 hn; omega
  · exact hf i hi

theorem Slice.owned_own {w w' : World} {s : Slice α} {i : Nat} (h : s.owned w w')
    (hi : i < s.capacity) : 0 < w'.own (s.at i) :=
  (Slice.owned_full h hi).1

theorem Slice.owned_next {w w' : World} {s : Slice α} (h : s.owned w w')
    (hc : 0 < s.capacity) : w.next ≤ s.id := by
  rcases h with hn | ⟨hle, _⟩
  · have := s.fits.2.2 hn; omega
  · exact hle

-- A slice with a share in a valid world existed before its next object.
theorem Slice.id_held {w : World} {s : Slice α} {k : Nat} (hv : w.valid)
    (pos : 0 < w.own (s.at k)) : s.id < w.next :=
  World.held hv pos

-- A frame keeps the value of a location that had a share at its start and
-- lies outside its region.
theorem Frame.heap_held {r : Loc → Prop} {start w : World} (h : Frame r start w) {l : Loc}
    (hv : start.valid) (pos : 0 < start.own l) (out : ¬ r l) : w.heap l = start.heap l :=
  (h.2.2.2 l (World.held hv pos)).2 out

-- A call keeps the locations of older objects outside its region.
theorem Frame.heap_outside {r : Loc → Prop} {start w : World} (h : Frame r start w) {l : Loc}
    (old : l.1 < start.next) (out : ¬ r l) : w.heap l = start.heap l :=
  (h.2.2.2 l old).2 out

theorem Frame.own_outside {r : Loc → Prop} {start w : World} (h : Frame r start w) {l : Loc}
    (old : l.1 < start.next) : w.own l = start.own l :=
  (h.2.2.2 l old).1

-- The same for the decoded value, in either direction.
theorem Frame.dec_held {r : Loc → Prop} {start w : World} (h : Frame r start w)
    {β : Type} [Mem β] {l : Loc} (hv : start.valid)
    (pos : 0 < start.own l) (out : ¬ r l) :
    (Mem.dec (w.heap l) : β) = Mem.dec (start.heap l) := by
  rw [Frame.heap_held h hv pos out]

theorem Frame.dec_held_symm {r : Loc → Prop} {start w : World} (h : Frame r start w)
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
  rw [World.alloc_full, if_neg (Nat.ne_of_lt (World.held hv h.1))]; exact h

theorem World.alloc_keeps_heap {w : World} {init : Nat → Val} {l : Loc} (hv : w.valid)
    (h : 0 < w.own l) : (w.alloc init).heap l = w.heap l := by
  rw [World.alloc_heap, if_neg (Nat.ne_of_lt (World.held hv h))]

-- The new object of an allocation is held in full.
theorem World.alloc_new_full {w : World} {init : Nat → Val} {l : Loc} (h : l.1 = w.next) :
    (w.alloc init).full l := by
  rw [World.alloc_full, if_pos h]; trivial

theorem World.alloc_new_own {w : World} {init : Nat → Val} {l : Loc} (h : l.1 = w.next) :
    0 < (w.alloc init).own l :=
  (World.alloc_new_full h).1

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
  World.held hv (Slice.owned_full h hc).1

-- An owned buffer is disjoint from a location that had a share before it.
theorem Slice.region_owned_ne {w w' : World} {s : Slice α} {lo hi : Int} {l : Loc}
    (h : s.owned w w') (hv : w.valid) (pos : 0 < w.own l) : ¬ s.region lo hi l := by
  have hx : l.1 < w.next := World.held hv pos
  intro hr
  rcases h with hn | ⟨hle, _⟩
  · rw [hr.1] at hn; exact Bool.false_ne_true hn
  · have : l.1 = s.id := hr.2.1
    omega

-- A frame keeps the value of a position that had a share at its start
-- and lies outside its region.
theorem Frame.heap_kept {r : Loc → Prop} {start w : World} {s : Slice α} {k : Nat}
    (h : Frame (InRegion r start) start w) (hv : start.valid) (pos : 0 < start.own (s.at k))
    (out : ¬ r (s.at k)) : w.heap (s.at k) = start.heap (s.at k) :=
  Frame.heap_at h (World.held hv pos)
    (fun hIn => hIn.elim out (fun hFresh => absurd (World.held hv pos) (Nat.not_lt_of_le hFresh)))

end GV.Mem

namespace GV.Mem.Close

-- Two propositions with the same head constant, or a head that is not a
-- constant, which unification may still match.
def sameHead (a b : Lean.Expr) : Bool :=
  match a.consumeMData.getAppFn, b.consumeMData.getAppFn with
  | .const x _, .const y _ => x == y
  | _, _ => true


attribute [go_mem_words_simp]
  GV.signed_word GV.signed_ofInt Int.toNat_natCast Int.natCast_nonneg GV.Automation.wordInj
  GV.Automation.wordLit GV.Automation.wordAddLit Int.bmod_eq_of_le Int.toNat_zero
  GV.Automation.signedIncLit GV.Automation.wordDecLit GV.Automation.wordToNat GV.Automation.toNatSucc Nat.max_eq_right
  Nat.max_eq_left Nat.max_le Nat.lt_min GV.Automation.wordEqZero Nat.le_refl Nat.zero_le
  Int.le_refl true_and and_true GV.Mem.Slice.at_fst GV.Mem.Ref.at_fst GV.Automation.maxSigned GV.Automation.minSigned
  GV.Automation.toNatMax GV.Mem.freshSlice_id GV.Mem.freshSlice_offset GV.Mem.freshSlice_size
  GV.Mem.freshSlice_capacity GV.Mem.freshSlice_nil GV.Mem.freshSlice_at GV.Mem.Slice.extend_id
  GV.Mem.Slice.extend_offset GV.Mem.Slice.extend_size GV.Mem.Slice.extend_capacity
  GV.Mem.Slice.extend_nil GV.Mem.Slice.extend_at GV.Mem.subslice_at GV.Mem.subslice_size
  GV.Mem.subslice_capacity GV.Mem.subslice_id GV.Mem.World.alloc_own GV.Mem.World.alloc_full
  GV.Mem.World.alloc_heap GV.Mem.World.alloc_next GV.Mem.World.write_own
  GV.Mem.World.write_full GV.Mem.World.write_heap GV.Mem.World.write_next GV.Mem.capacity_pos
  GV.Mem.zeros_apply GV.Mem.copied_apply GV.Mem.Mem.dec_enc GV.Mem.Slice.at_eq_at
  GV.Mem.Ref.at_eq_at GV.Mem.Ref.new_nil GV.Mem.Ref.new_id GV.Mem.Ref.new_at GV.Mem.cells_apply
  List.getD_cons_zero List.getD_cons_succ eq_self and_self ite_true ite_false Prod.mk.injEq Nat.lt_irrefl not_false_eq_true
  Int.ofNat_eq_coe Nat.add_zero Nat.zero_add GV.Mem.Slice.getD_contents GV.Mem.getD_view GV.low_natural false_and and_false exists_false not_false_eq_true GV.getD_take
  Nat.min_eq_left Nat.min_eq_right

-- Evaluate the target, or the given hypotheses: words of naturals as
-- naturals, fresh slices, views, extended slices, written and allocated
-- worlds, with the bounds of the slices it names.
syntax "go_mem_words" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| go_mem_words $[$loc]?) => `(tactic| (
    go_mem_bounds
    try simp (config := { contextual := true }) (disch := omega) only [go_mem_words_simp, Int.reduceToNat, BitVec.reduceAdd, BitVec.reduceToInt, Int.reduceLE, Int.reduceLT, ↓reduceIte, Nat.reduceEqDiff] $[$loc]?))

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
        -- Reduction would open a negation too.
        let (xs, _, body) ← if t.isAppOfArity ``Not 1 then forallMetaTelescope ty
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

syntax "go_mem_unwritten" : tactic

-- Declared here, defined after `go_mem_access`.
syntax "go_mem_disjoint" : tactic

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
  | go_mem_unwritten
  | go_mem_disjoint
  -- A variable location in the region of one of several borrows.
  | exact Or.inl (by with_reducible assumption)
  | exact Or.inr (by with_reducible assumption)
  | exact Or.inr (Or.inl (by with_reducible assumption))
  | exact Or.inr (Or.inr (by with_reducible assumption))
  | (simp only [GV.Mem.Ref.region_at, GV.Mem.Slice.region_at_iff, GV.Mem.Dict.region, and_self, Int.toNat_natCast,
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

-- A step that exceeds the recursion depth fails like any other. Running out
-- of heartbeats still stops the proof.
def closes (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  let done ← tryCatchRuntimeEx (return (← runOn g tac) matches some []) fun ex => do
    if ex.isMaxRecDepth then return false else throw ex
  unless done do saved.restore
  return done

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

-- The world and location of a permission goal `0 < w.own l` or `w.full l`.
def permission? (t : Lean.Expr) : Option (Bool × Lean.Expr × Lean.Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``World.full 2 then some (true, t.getArg! 0, t.getArg! 1)
  else if t.isAppOfArity ``LT.lt 4 then
    let own := (t.getArg! 3).consumeMData
    if own.isAppOfArity ``World.own 2 then some (false, own.getArg! 0, own.getArg! 1) else none
  else none

-- The ownership of a slice backing or of a pointed-to object.
def isOwned (t : Lean.Expr) : Bool :=
  t.isAppOfArity ``Slice.owned 4 || t.isAppOfArity ``Ref.owned 4

-- How many calls and stores a permission or a value is followed back. Each
-- step leads to an earlier world, so the bound only cuts off long bodies.
def frameDepth := 8

-- Prove a permission by a hypothesis that grants it for a region, by an
-- owned slice, or by a frame from an earlier world.
partial def access (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  if fuel == 0 then return false
  let t ← instantiateMVars (← g.getType)
  let some (full, w, _) := permission? t | return false
  -- A hypothesis whose conclusion is this permission, or an owned slice.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let grant := ty.isAppOfArity ``Ref.granted 5
    unless isOwned ty || grant || sameHead ty.getForallBody t do continue
    let saved ← saveState
    try
      let gs ← if ty.isAppOfArity ``Slice.owned 4 then
          applyWith g (if full then ``Slice.owned_full else ``Slice.owned_own) 5 d.toExpr
        else if ty.isAppOfArity ``Ref.owned 4 then
          applyWith g (if full then ``Ref.owned_full else ``Ref.owned_own) 5 d.toExpr
        else if grant then
          applyWith g (if full then ``Ref.granted_full else ``Ref.granted_own) 6 d.toExpr
        else g.apply d.toExpr
      if ← allSide gs then return true
    catch _ => pure ()
    saved.restore
  let wt := (← instantiateMVars w).consumeMData
  -- A write keeps every share.
  if wt.isAppOfArity ``World.write 3 then
    let saved ← saveState
    try
      let lemma := if full then ``World.write_keeps_full else ``World.write_keeps_own
      let gs ← g.apply (← mkConstWithFreshMVarLevels lemma)
      if let [g'] := (← gs.filterM fun g' => return !(← g'.isAssigned)) then
        if ← access g' (fuel - 1) then return true
    catch _ => pure ()
    saved.restore
  -- An allocation grants its new object in full, and keeps the shares of
  -- existing objects.
  if wt.isAppOfArity ``World.alloc 2 then
    let saved ← saveState
    try
      let lemma := if full then ``World.alloc_new_full else ``World.alloc_new_own
      let gs ← g.apply (← mkConstWithFreshMVarLevels lemma)
      if ← allSide gs then return true
    catch _ => pure ()
    saved.restore
  if wt.isAppOfArity ``World.alloc 2 then
    let saved ← saveState
    try
      let lemma := if full then ``World.alloc_keeps_full else ``World.alloc_keeps_own
      let gs ← g.apply (← mkConstWithFreshMVarLevels lemma)
      let mut ok := true
      for g' in gs do
        if ← g'.isAssigned then continue
        let t' ← instantiateMVars (← g'.getType)
        if (permission? t').isSome then
          unless ← access g' (fuel - 1) do ok := false; break
        else unless ← allSide [g'] do ok := false; break
      if ok then return true
    catch _ => pure ()
    saved.restore
  -- A frame from an earlier world, which keeps existing shares.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Frame 3 do continue
    unless ← isDefEq (ty.getArg! 2) w do continue
    let saved ← saveState
    try
      let gs ← applyWith g (if full then ``Frame.keeps_full else ``Frame.keeps_own) 4 d.toExpr
      -- The validity of the earlier world, then its permission.
      let mut ok := true
      for g' in gs do
        if ← g'.isAssigned then continue
        let t' ← instantiateMVars (← g'.getType)
        if (permission? t').isSome then
          unless ← access g' (fuel - 1) do ok := false; break
        else unless ← allSide [g'] do ok := false; break
      if ok then return true
    catch _ => pure ()
    saved.restore
  return false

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
  evalTactic (← `(tactic| try simp only [GV.Mem.World.write_own, GV.Mem.World.write_full]))
  let g ← getMainGoal
  if ← access g frameDepth then
    setGoals rest
  -- A share of the new object of an allocation.
  else
    let newObject ← `(tactic| (simp (disch := omega) only [if_true, GV.Mem.World.alloc_own,
      GV.Mem.World.alloc_full, GV.Mem.Slice.at_fst, GV.Mem.Slice.extend_id, GV.Mem.freshSlice_id,
      GV.Mem.Slice.extend_at, GV.Mem.freshSlice_at, ↓reduceIte, GV.Mem.capacity_pos]; done))
    if ← closes g newObject then
      setGoals rest
      return
    saved.restore
    throwError "go_mem_access: no grant for this permission"

-- A location outside a frame's region: the region of a read-only borrow
-- is empty, and an existing object lies below the start's `next`.
elab_rules : tactic
  | `(tactic| go_mem_unwritten) => do
    let g ← getMainGoal
    let rest := (← getGoals).tail
    let t ← g.withContext do instantiateMVars (← g.getType)
    unless t.consumeMData.isAppOfArity ``Not 1 do throwError "go_mem_unwritten: not a negation"
    let saved ← saveState
    setGoals [g]
    try
      evalTactic (← `(tactic| (
        dsimp only [$(mkIdent `program):ident, GV.Mem.InRegion]
        simp only [not_or, not_false_eq_true, true_and, Nat.not_le]
        first
          | done
          | (refine GV.Mem.World.held ?_ ?_
             · with_reducible assumption
             · go_mem_access))))
      setGoals rest
    catch _ =>
      saved.restore
      throwError "go_mem_unwritten: the location may lie in the region"

-- A position of an older slice lies outside an owned buffer's region.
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

elab_rules : tactic
  | `(tactic| go_mem_disjoint) => do
    let g ← getMainGoal
    let rest := (← getGoals).tail
    let owned ← g.withContext do
      (← getLCtx).decls.toList.filterMapM fun
        | some d => do
          let ty ← instantiateMVars d.type
          return if ty.isAppOfArity ``Slice.owned 4 then some d.userName else none
        | none => return none
    for h in owned do
      let saved ← saveState
      setGoals [g]
      try
        evalTactic (← `(tactic| (
          apply GV.Mem.Slice.region_owned_ne $(mkIdent h):ident (by with_reducible assumption)
          go_mem_access)))
        if (← getGoals).isEmpty then setGoals rest; return
      catch _ => pure ()
      saved.restore
    throwError "go_mem_disjoint: no owned buffer excludes this position"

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
-- of it, and that an owned one is new. Two such facts tell objects apart.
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
          (← mkAppM ``LT.lt #[mkNatLit 0, ← mkAppM ``World.own #[ty.getArg! 0, ← mkAppM ``Ref.at #[p, mkNatLit 0]]])
        if ← access pos.mvarId! 3 then
          let proof ← mkAppM ``Ref.id_held #[d.toExpr, pos]
          return some (← instantiateMVars proof, ← inferType proof)
        return none
      if let some (proof, fact) := found then
        g := (← g.note `held proof fact).2
        break
      saved.restore
  for d in decls do
    if d.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars d.type
    unless ty.isAppOfArity ``Ref.owned 4 do continue
    let saved ← saveState
    let found ← g.withContext do
      let nonnil ← mkFreshExprSyntheticOpaqueMVar
        (← mkEq (← mkAppM ``Ref.nil #[ty.getArg! 3]) (mkConst ``Bool.false))
      if ← closes nonnil.mvarId! (← `(tactic| first | with_reducible assumption | go_mem_fact)) then
        let proof ← mkAppM ``Ref.owned_next #[d.toExpr, nonnil]
        return some (← instantiateMVars proof, ← inferType proof)
      return none
    if let some (proof, fact) := found then
      g := (← g.note `new proof fact).2
    else saved.restore
  -- The outcome of a comparison of two objects.
  for d in decls do
    if d.isImplementationDetail then continue
    let facts ← g.withContext do
      let ty ← instantiateMVars d.type
      if ← isProp ty then conjuncts d.toExpr ty else return #[]
    for (h, ty) in facts do
      let some (_, l, r) := ty.eq? | continue
      unless l.isAppOfArity ``Ref.same 3 do continue
      let saved ← saveState
      let found ← g.withContext do
        let nonnil : Lean.Expr → TacticM (Option Lean.Expr) := fun p => do
          let m ← mkFreshExprSyntheticOpaqueMVar
            (← mkEq (← mkAppM ``Ref.nil #[p]) (mkConst ``Bool.false))
          let ok ← closes m.mvarId! (← `(tactic| first | with_reducible assumption | go_mem_fact))
          return if ok then some m else none
        let some hp ← nonnil (l.getArg! 1) | return none
        let proof ← if r.isConstOf ``Bool.true then mkAppM ``Ref.id_eq #[h, hp] else do
          let some hq ← nonnil (l.getArg! 2) | return none
          mkAppM ``Ref.id_ne #[h, hp, hq]
        return some (← instantiateMVars proof, ← inferType proof)
      if let some (proof, fact) := found then
        g := (← g.note `compared proof fact).2
      else saved.restore
  return g

-- Note the order of allocation identities: each frame's `next` grows, and
-- an owned buffer with capacity lies below the `next` of its world.
elab "go_mem_held" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let mut g := g
  let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars d.type
    if ty.isAppOfArity ``Frame 3 then
      let p ← g.withContext do mkAppM ``Frame.next_le #[d.toExpr]
      g := (← g.note `next_le p).2
    else if ty.isAppOfArity ``Slice.owned 4 then
      let m ← g.withContext do
        let t ← mkAppM ``Slice.owned_held #[d.toExpr]
        let (xs, _, body) ← forallMetaTelescopeReducing (← inferType t)
        pure (mkAppN t xs, xs, body)
      let (p, xs, body) := m
      let saved ← saveState
      if ← premises (xs.toList.map (·.mvarId!)) then
        g := (← g.note `held (← instantiateMVars p) (← instantiateMVars body)).2
      else saved.restore
  g ← heldPointers g
  setGoals (g :: rest)

-- A new slice lies at or above the identity of an earlier world.
macro "go_mem_fresh" : tactic => `(tactic| (
  simp only [GV.Mem.Slice.at_fst, GV.Mem.Ref.at_fst]
  apply GV.Mem.Slice.owned_next
  all_goals first | with_reducible assumption | go_mem_arith))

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
  try simp (disch := omega) only [BitVec.toInt_add, BitVec.toInt_sub, BitVec.reduceToInt,
    Int.bmod_eq_of_le, Int.sub_zero, Int.add_zero] at *
  first | done | omega))

-- Read written and allocated worlds at known locations.
macro "go_mem_heap" loc:(Parser.Tactic.location)? : tactic => `(tactic|
  simp (disch := omega) only [GV.Mem.World.write_heap, GV.Mem.World.alloc_heap,
    GV.Mem.World.write_next, GV.Mem.World.alloc_next, GV.Mem.World.write_own,
    GV.Mem.World.write_full, GV.Mem.World.alloc_own, GV.Mem.World.alloc_full, GV.Mem.capacity_pos,
    GV.Mem.Slice.at_eq_at, GV.Mem.Ref.at_eq_at, GV.Mem.Ref.at_eq_iff, GV.Mem.Ref.pair_eq_at, GV.Mem.Ref.at_eq_pair,
    GV.Mem.Ref.at_fst, GV.Mem.Ref.new_at, GV.Mem.Ref.new_id, GV.Mem.Mem.dec_enc,
    GV.Mem.cells_apply, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq, eq_self,
    and_self, and_true, true_and, and_false, false_and, ite_true, ite_false, ↓reduceIte,
    Nat.reduceEqDiff, if_neg, if_pos, BitVec.reduceAdd] $[$loc]?)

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
  evalTactic (← `(tactic| try simp (disch := omega) only [GV.Mem.World.write_heap,
    GV.Mem.World.alloc_heap, GV.Mem.Slice.at_eq_at, GV.Mem.Ref.at_eq_at, GV.Mem.Mem.dec_enc,
    GV.Mem.freshSlice_at, GV.Mem.freshSlice_id, GV.Mem.freshSlice_offset, Prod.mk.injEq,
    GV.Mem.Slice.pair_eq_at, GV.Mem.Slice.at_eq_pair, GV.Mem.Ref.new_at, GV.Mem.Ref.new_id,
    GV.Mem.cells_apply, List.getD_cons_zero, List.getD_cons_succ, eq_self, and_self,
    ↓reduceIte, Nat.reduceEqDiff, ite_true, ite_false, if_neg, if_pos]))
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
      unless (← instantiateMVars d.type).isAppOfArity ``Frame 3 do continue
      for lemma in [``Frame.dec_held, ``Frame.dec_held_symm] do
        let p ← mkAppM lemma #[d.toExpr]
        out := out.push (p, ← inferType p)
    pure out
  if ← chain g facts 3 then
    setGoals rest
  else
    saved.restore
    throwError "go_mem_value: no chain of equations"



-- A known content as a rewrite rule from the stored value.
theorem literal_dec {n k : Nat} {v : Val} :
    (BitVec.ofNat n k = Mem.dec v) = (Mem.dec v = BitVec.ofNat n k) :=
  propext eq_comm

-- Discharge a side condition of `Frame.heap_outside`: the object is old, or
-- the location belongs to none of the objects a call writes.
macro "go_mem_outside" : tactic => `(tactic| (
  try simp only [GV.Mem.Ref.region, GV.Mem.Ref.at, GV.Mem.Ref.new_nil, GV.Mem.Ref.new_id,
    GV.Mem.World.alloc_next, GV.Mem.World.write_next, not_false_eq_true, not_or, not_and,
    and_true, true_and, forall_const, true_implies]
  try omega
  done))

-- Read the locations of known objects before the calls that keep them.
elab "go_mem_frames" loc:(Parser.Tactic.location)? : tactic => do
  let g ← getMainGoal
  let frames ← g.withContext do
    (← getLCtx).decls.toList.reverse.filterMapM fun
      | some d => do
        let ty ← instantiateMVars d.type
        return if !d.isImplementationDetail && ty.isAppOfArity ``Frame 3 then some d.fvarId else none
      | none => return none
  for f in frames do
    let some g ← (do try return some (← getMainGoal) catch _ => return none) | return
    let known ← g.withContext do return (← getLCtx).contains f
    if known then
      let h ← g.withContext do Term.exprToSyntax (.fvar f)
      evalTactic (← `(tactic| try simp (disch := go_mem_outside) only
        [GV.Mem.Frame.heap_outside $h, GV.Mem.Frame.own_outside $h] $[$loc]?))

-- A value or a permission read through a pointer after stores and
-- allocations. Two pointers may name the same object: split on which store
-- wrote the location, as far as the order of identities leaves it open.
macro "go_mem_alias" : tactic => `(tactic| (
  try subst_vars
  try go_mem_held
  try simp only [GV.Mem.Ref.new_at, GV.Mem.Ref.new_id, GV.Mem.Ref.new_nil,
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
            try simp only [GV.Mem.Mem.dec_enc, GV.Mem.capacity_pos, Bool.false_eq, Bool.true_eq,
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
        return if ty.isAppOfArity ``Frame 3 then some d.userName else none
      | none => return none
  for f in frames do
    let saved ← saveState
    setGoals [g]
    try
      let fi := mkIdent f
      evalTactic (← `(tactic| (
        rw [← GV.Mem.Frame.heap_kept $fi:ident]
        -- The value, then that the position had a share and lies outside
        -- the region.
        first | go_mem_fact | go_mem_value | go_mem_arith
        all_goals first
          | with_reducible assumption
          | go_mem_access
          | (dsimp only [$(mkIdent `program):ident]; simp only [not_false_eq_true]))))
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
    unless ty.isAppOfArity ``Frame 3 do continue
    let mut locs : Array Lean.Expr := #[]
    for e in collectPositions.subterms t do
      if e.isAppOfArity ``World.heap 2 && !e.hasLooseBVars && e.getArg! 0 == ty.getArg! 2 then
        unless locs.contains (e.getArg! 1) do locs := locs.push (e.getArg! 1)
    for l in locs do
      let saved ← saveState
      try
        let p ← mkAppOptM ``Frame.heap_held #[none, none, none, some d.toExpr, some l]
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

/-! ### Branch conditions -/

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
      let ne ← mkDecideProof (mkNot (← mkEq b b'))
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

/-! ### Ownership of call results -/

-- An owned slice stays owned across the frames of later calls.
partial def ownedAcross (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  if ← closes g (← `(tactic| with_reducible first | assumption | exact Or.inl rfl)) then return true
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless isOwned t do return false
  -- The zero slice is nil. Unfold nothing else: evaluating the descriptor
  -- of a `make` may not finish.
  if (t.getArg! 3).consumeMData.isAppOf ``Inhabited.default then
    if ← closes g (← `(tactic| exact Or.inl rfl)) then return true
  if fuel == 0 then return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Frame 3 && ty.getArg! 2 == t.getArg! 2 do continue
    let saved ← saveState
    let m ← mkFreshExprSyntheticOpaqueMVar (mkAppN t.getAppFn (t.getAppArgs.set! 2 (ty.getArg! 1)))
    let v ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``World.valid #[ty.getArg! 1])
    if ← closes v.mvarId! (← `(tactic| with_reducible assumption)) then
      if ← ownedAcross m.mvarId! (fuel - 1) then
        let lemma := if t.isAppOfArity ``Ref.owned 4 then ``Ref.owned_frame else ``Slice.owned_frame
        g.assign (← mkAppM lemma #[m, d.toExpr, v])
        return true
    saved.restore
  return false

elab "go_mem_owned_across" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  unless ← ownedAcross g frameDepth do throwError "go_mem_owned_across: no frames lead to this world"
  setGoals rest

-- State `r_owned : r.owned world w'` for each call result `r` with a fact
-- `preserved w w' s r` whose argument `s` is owned or nil and whose result
-- has capacity. Earlier results come first, so a chain of calls passes
-- ownership along.
elab "go_mem_owners" : tactic => withMainContext do
  let some start := (← getLCtx).findFromUserName? `world | return
  let mut g ← getMainGoal
  let rest := (← getGoals).tail
  let preserved ← (← getLCtx).decls.toList.filterMapM fun
    | some d => do
      let ty ← instantiateMVars d.type
      return if ty.isAppOfArity ``Slice.preserved 5 then some (d, ty) else none
    | none => return none
  for (d, ty) in preserved do
    let r := ty.getArg! 4
    let name ← g.withContext do
      if let .fvar id := r then return Name.mkSimple s!"{(← id.getUserName).eraseMacroScopes}_owned"
      return `owned
    let goal ← mkAppM ``Slice.owned #[start.toExpr, ty.getArg! 2, r]
    let m ← g.withContext do mkFreshExprSyntheticOpaqueMVar goal
    let tac ← `(tactic| (
      apply GV.Mem.Slice.owned_of_preserved (hp := $(mkIdent d.userName):ident)
      -- The argument is owned or nil, the call's frame and validity, and
      -- the result's capacity.
      all_goals first
        | with_reducible assumption
        | go_mem_owned_across
        | exact Nat.le_refl _
        | (apply GV.Mem.Frame.next_le; with_reducible assumption)
        | (with_reducible (repeat' first | assumption | apply GV.Mem.valid_write | apply GV.Mem.valid_alloc); done)
        | go_mem_arith
        | (go_mem_held; go_mem_arith)))
    if ← closes m.mvarId! tac then
      g := (← g.note name m).2
  setGoals (g :: rest)

-- Compare allocation identities: calls, stores and allocations only add
-- objects.
macro "go_mem_order" : tactic => `(tactic| (
  try subst_vars
  go_mem_held
  try simp only [GV.Mem.Ref.new_id, GV.Mem.World.alloc_next, GV.Mem.World.write_next] at *
  go_mem_arith))

/-! ### Goals -/

-- Replace a pointer by one that a fact states it equals, such as a result
-- under `ensures result == p`.
partial def unifyPointers (g : MVarId) (fuel : Nat) : TacticM MVarId := do
  if fuel == 0 then return g
  let facts ← g.withContext do
    (← getLCtx).decls.toList.filterMapM fun
      | some d => do
        if d.isImplementationDetail then return none
        let ty ← instantiateMVars d.type
        if (ty.find? (·.isAppOf ``Ref.same)).isSome && (← isProp ty) then
          return some (← conjuncts d.toExpr ty)
        return none
      | none => return none
  for (h, ty) in facts.toArray.flatten do
    unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isConstOf ``Bool.true do continue
    let same := (ty.getArg! 1).consumeMData
    unless same.isAppOfArity ``Ref.same 3 do continue
    let (p, q) := (same.getArg! 1, same.getArg! 2)
    if p == q || p.hasLooseBVars || q.hasLooseBVars then continue
    let saved ← saveState
    let found ← g.withContext do
      let nonnil ← mkFreshExprSyntheticOpaqueMVar (mkOr
        (← mkEq (← mkAppM ``Ref.nil #[p]) (mkConst ``Bool.false))
        (← mkEq (← mkAppM ``Ref.nil #[q]) (mkConst ``Bool.false)))
      unless ← closes nonnil.mvarId! (← `(tactic| first
          | (left; first | with_reducible assumption | go_mem_fact)
          | (right; first | with_reducible assumption | go_mem_fact))) do return none
      let eq ← mkAppM ``Ref.eq_of_same #[h, nonnil]
      if (q.find? (· == p)).isNone then return some eq
      return some (← mkEqSymm eq)
    if let some eq := found then
      let (_, g') ← g.note `equal eq
      let e := mkIdent `equal
      if let some [g''] ← runOn g' (← `(tactic| simp only [$e:ident] at *)) then
        return ← unifyPointers g'' (fuel - 1)
    saved.restore
  return g

macro "go_mem_dict" : tactic => `(tactic| (
  try subst_vars
  try simp (disch := first | with_reducible assumption | go_mem_fact) only [GV.Mem.Dict.value_update,
    GV.DictOf.get_update]
  first
    | done
    | rfl
    | (split <;> simp [*]; done)
    -- The lookup in the map before the store decides the goal.
    | (simp only [GV.Mem.Dict.get_value] at *
       generalize List.find? _ _ = found at *
       cases found <;> (simp at *; try assumption); done)))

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
            if d.isImplementationDetail then return none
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
  if isOwned t || t.isAppOfArity ``Slice.preserved 5 then
    if ← closes g (← `(tactic| go_mem_owned_across)) then return []
    let unfoldHead ← if t.isAppOfArity ``Slice.owned 4 then `(tactic| unfold GV.Mem.Slice.owned)
      else if t.isAppOfArity ``Ref.owned 4 then `(tactic| unfold GV.Mem.Ref.owned)
      else `(tactic| unfold GV.Mem.Slice.preserved)
    match ← runOn g unfoldHead with
    | some [g'] => return ← closeParts g'
    | _ => return [g]
  if t.isAppOfArity ``Ref.granted 5 then
    match ← runOn g (← `(tactic| unfold GV.Mem.Ref.granted)) with
    | some [g'] => return ← closeParts g'
    | _ => return [g]
  if t.isAppOfArity ``InRegion 3 then
    -- The object of a call's result: new, or among those the call was lent.
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``Ref.granted 5 do continue
      let saved ← saveState
      let done ← try
          let gs ← applyWith g ``Ref.granted_region 8 d.toExpr
          let mut ok := true
          for g' in gs do
            if ← g'.isAssigned then continue
            let nested := (← instantiateMVars (← g'.getType)).isForall
            -- The region may contain the object itself: use each fact once.
            ok ← if nested then pure (← closeParts (← g'.tryClear d.fvarId)).isEmpty else closes g' (← `(tactic| first
              | with_reducible assumption
              | exact Nat.le_refl _
              | go_mem_fact
              | go_mem_order))
            unless ok do break
          pure ok
        catch _ => pure false
      if done then return []
      saved.restore
    match ← runOn g (← `(tactic| unfold GV.Mem.InRegion)) with
    | some [g'] => return ← closeParts g'
    | _ => return [g]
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
    return [g]
  -- The contents of a map after a store.
  if (t.find? fun e => e.isAppOf ``Dict.value || e.isAppOf ``Dict.entries).isSome then
    if ← closes g (← `(tactic| go_mem_dict)) then return []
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
        try simp only [Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq] at $case_:ident
        try subst $case_:ident))) then
      let split ← saveState
      if (← closeParts g').isEmpty then return []
      split.restore
      -- The case can settle a fact, such as `result == p` for a pointer.
      if let some gs ← runOn g' (← `(tactic| go_mem_branches)) then
        let gs ← gs.mapM (unifyPointers · 4)
        if (← gs.mapM closeParts).flatten.isEmpty then return []
    saved.restore
    return [g]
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
    then pure [← `(tactic| go_mem_signed)]
    else if t.isAppOfArity ``Not 1 && (t.getArg! 0).consumeMData.isAppOfArity ``Eq 3 &&
        ((t.getArg! 0).consumeMData.getArg! 0).isAppOf ``BitVec then
      pure [← `(tactic| (refine fun h => absurd (congrArg BitVec.toInt h) ?_; go_mem_signed))]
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
        ← `(tactic| go_mem_value), ← `(tactic| go_mem_unframe), ← `(tactic| go_mem_bounded), reframed]
    else if heap then
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_fact),
        ← `(tactic| go_mem_arith), ← `(tactic| go_mem_bounded), ← `(tactic| go_mem_unframe), ← `(tactic| go_mem_value),
        reframed,
        -- A property of an element that a store to another position kept.
        ← `(tactic| (subst_vars; go_mem_heap; first | go_mem_fact | go_mem_bounded | go_mem_arith))]
    else
      pure [← `(tactic| with_reducible assumption), ← `(tactic| go_mem_arith),
        ← `(tactic| go_mem_fact), ← `(tactic| go_mem_side), ← `(tactic| go_mem_fresh),
        ← `(tactic| (apply GV.Automation.eqWordOfToInt <;> go_mem_arith)),
        ← `(tactic| go_mem_value), ← `(tactic| go_mem_bounded),
        ← `(tactic| (go_mem_held; go_mem_arith)),
        ← `(tactic| with_reducible exact GV.Mem.Ref.same_self _),
        -- A new object differs from every earlier one.
        ← `(tactic| (
          with_reducible apply GV.Mem.Ref.same_of_id_ne
          · go_mem_order
          · first
            | exact Or.inl (GV.Mem.Ref.new_nil _)
            | exact Or.inr (GV.Mem.Ref.new_nil _)
            | (left; go_mem_fact)
            | (right; go_mem_fact))),
        -- Words that do not wrap around, such as `n - i` below a loop bound.
        ← `(tactic| go_mem_signed)]
  for tac in steps ++ signed do
    if ← closes g tac then return []
  -- Objects behind pointers, which may be new or shared by two pointers.
  let memory := (t.find? fun e => e.isConstOf ``World.heap || e.isConstOf ``World.own ||
    e.isConstOf ``World.full || e.isConstOf ``World.next || e.isConstOf ``Ref.id).isSome
  -- A goal about results of calls can depend on a new object too.
  let object ← (← getLCtx).decls.toList.anyM fun d? => do
    let some d := d? | return false
    return !d.isImplementationDetail && ((← instantiateMVars d.type).find? (·.isAppOf ``Ref.new)).isSome
  if memory || object then
    if ← closes g (← `(tactic| go_mem_alias)) then return []
  return [g]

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
    if (← closeParts m.mvarId!).isEmpty then return some []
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

-- The parts `closeParts` leaves, tried again with the facts the branch
-- conditions decide. An infinite loop has no exit to prove anything about.
def closeAll (g : MVarId) : TacticM (List MVarId) := do
  let vacuous ← g.withContext do
    (← getLCtx).anyM fun d => do
      let ty ← instantiateMVars d.type
      return ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isConstOf ``Bool.true &&
        (ty.getArg! 2).isConstOf ``Bool.false
  if vacuous then
    if ← closes g (← `(tactic| contradiction)) then return []
  let parts ← closeParts (← unifyPointers g 4)
  let parts ← parts.mapM fun part => do
    let saved ← saveState
    if let some gs ← runOn part (← `(tactic| go_mem_branches)) then
      -- A condition can also decide that two pointers are equal.
      let gs ← gs.mapM (unifyPointers · 4)
      if (← gs.mapM closeParts).flatten.isEmpty then return []
    saved.restore
    return [part]
  return parts.flatten

-- `go_mem_close` closes the main goal or leaves it unchanged.
elab "go_mem_close" : tactic => do
  let saved ← saveState
  let rest := (← getGoals).tail
  evalTactic (← `(tactic| try go_mem_defs))
  evalTactic (← `(tactic| try go_mem_words))
  if (← getGoals).length == rest.length then return
  -- Many conditions need no ownership facts.
  if ← closes (← getMainGoal) (← `(tactic| first | go_mem_fact | go_mem_arith)) then
    setGoals rest
    return
  evalTactic (← `(tactic| try go_mem_owners))
  let g ← getMainGoal
  if (← closeAll g).isEmpty then
    setGoals rest
  else
    saved.restore
    throwError "go_mem_close: a part of the goal stays open"

-- `go_mem_step` closes the parts of the main goal it can and leaves the
-- others as goals.
elab "go_mem_step" : tactic => do
  let rest := (← getGoals).tail
  evalTactic (← `(tactic| try go_mem_defs))
  evalTactic (← `(tactic| try go_mem_words))
  if (← getGoals).length == rest.length then return
  -- Many conditions need no ownership facts.
  if ← closes (← getMainGoal) (← `(tactic| first | go_mem_fact | go_mem_arith)) then
    setGoals rest
    return
  evalTactic (← `(tactic| try go_mem_owners))
  let g ← getMainGoal
  let open_ ← closeAll g
  setGoals (open_ ++ rest)

-- The automatic proof: close the named conditions with directed steps, or
-- else run `go_mem_quick`. The first attempt stops at an open condition. Each
-- attempt has the whole heartbeat budget, and running out of it in the first
-- one only moves on to the second.
elab "go_mem_auto " prog:term : tactic => do
  let saved ← saveState
  let directed : TacticM Bool := Tactic.withoutRecover do
    Term.withoutErrToSorry (evalTactic (← `(tactic| (go_mem_vcs $prog; all_goals go_mem_close))))
    return (← getGoals).isEmpty
  let done ← tryCatchRuntimeEx (withCurrHeartbeats directed) fun _ => return false
  unless done do
    saved.restore
    withCurrHeartbeats (evalTactic (← `(tactic| go_mem_quick $prog)))

end GV.Mem.Close

end
