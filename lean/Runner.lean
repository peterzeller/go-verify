import Execute

open GV.Mem

namespace GV.Concrete

-- The native worker uses unsigned words and one-based allocation IDs.
-- Keep the entire input backing, including cells outside a slice's view.
structure Input where
  words : List Nat
  objects : List (Nat × Array Val) := []
  next : Nat := 1

abbrev Reader := StateT Input Option

def nextWord : Reader Nat := do
  let s ← get
  let n :: rest := s.words | failure
  set { s with words := rest }
  return n

def register (id : Nat) (slots : Array Val) : Reader Unit := do
  if id != 0 then
    modify fun s => { s with objects := (id, slots) :: s.objects, next := max s.next (id+1) }

structure Output where
  input : Input
  final : World

class Codec (α : Type) where
  read : Reader α
  write : Output → α → List Nat

open Codec

instance : Codec Nat := ⟨nextWord, fun _ n => [n]⟩
instance : Codec Unit := ⟨pure (), fun _ _ => []⟩
instance : Codec Bool := ⟨do return (← nextWord) != 0, fun _ b => [b.toNat]⟩
instance : Codec (BitVec n) := ⟨do return BitVec.ofNat n (← nextWord), fun _ b => [b.toNat]⟩
instance : Codec Float := ⟨do return Float.ofBits (UInt64.ofNat (← nextWord)), fun _ b => [b.toBits.toNat]⟩
instance : Codec Float32 := ⟨do return Float32.ofBits (UInt32.ofNat (← nextWord)), fun _ b => [b.toBits.toNat]⟩

instance [Codec α] [Codec β] : Codec (α × β) where
  read := do return (← Codec.read, ← Codec.read)
  write out p := write out p.1 ++ write out p.2

instance [Codec α] : Codec (List α) where
  read := do (List.range (← nextWord)).mapM fun _ => Codec.read
  write out xs := xs.length :: xs.flatMap (write out)

-- Top-level struct fields occupy separate slots. Nested structs are values.
class Slots (α : Type) where
  pack : α → List Val

instance : Slots Unit := ⟨fun _ => []⟩
instance [Mem α] [Slots β] : Slots (α × β) :=
  ⟨fun p => Mem.enc p.1 :: Slots.pack p.2⟩

-- A pointer to a scalar or to another pointer keeps the value in slot 0.
instance : Slots (BitVec n) := ⟨fun v => [Mem.enc v]⟩
instance : Fields (BitVec n) := ⟨1, fun h => Mem.dec (h 0)⟩
instance : Slots Bool := ⟨fun v => [Mem.enc v]⟩
instance : Fields Bool := ⟨1, fun h => Mem.dec (h 0)⟩
instance : Slots Bytes := ⟨fun v => [Mem.enc v]⟩
instance : Fields Bytes := ⟨1, fun h => Mem.dec (h 0)⟩
instance : Slots (Ref α) := ⟨fun v => [Mem.enc v]⟩
instance : Fields (Ref α) := ⟨1, fun h => Mem.dec (h 0)⟩

instance [Mem α] : Slots (Slice α) := ⟨fun v => [Mem.enc v]⟩
instance [Mem α] : Fields (Slice α) := ⟨1, fun h => Mem.dec (h 0)⟩
instance : Slots (Dict κ α) := ⟨fun v => [Mem.enc v]⟩
instance : Fields (Dict κ α) := ⟨1, fun h => Mem.dec (h 0)⟩
instance [Mem α] : Slots (Arr n α) := ⟨fun v => [Mem.enc v]⟩
instance [Mem α] : Fields (Arr n α) := ⟨1, fun h => Mem.dec (h 0)⟩

instance [Codec α] : Codec (Arr n α) where
  read := do
    let xs ← (List.range n).mapM fun _ => (Codec.read : Reader α)
    if h : xs.length = n then return ⟨xs, h⟩ else failure
  write out a := a.items.flatMap (write out)

instance [Codec α] [Slots α] [Fields α] : Codec (Ref α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    unless nil do register i (Slots.pack (α := α) (← Codec.read)).toArray
    return if nil then default else Ref.new α i
  -- Go identifies only the caller's objects, so nil and new ones report 0.
  write out p := (if p.nil || out.input.next ≤ p.id then 0 else p.id) :: p.nil.toNat ::
    (if p.nil then [] else
    write out (Fields.gather (α := α) (fun j => out.final.heap (p.at j))))

instance [Codec α] [Mem α] : Codec (Slice α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    let off ← nextWord
    let len ← nextWord
    let cap ← nextWord
    let xs : List α ← Codec.read
    if nil then
      return default
    else if h : len ≤ cap ∧ off + cap ≤ xs.length ∧ cap < wordLimit then
      register i (xs.map Mem.enc).toArray
      return ⟨i, off, len, cap, false, ⟨h.1, h.2.2, nofun⟩, nofun⟩
    else failure
  write out s :=
    let fresh := out.input.next ≤ s.id
    let n := if fresh then s.capacity else ((out.input.objects.lookup s.id).getD #[]).size
    let offset := if fresh then s.offset else 0
    let xs := (List.range n).map fun i => Mem.dec (α := α) (out.final.heap (s.id,offset+i))
    (if fresh then 0 else s.id) :: s.nil.toNat :: (if fresh then 0 else s.offset) ::
      s.size :: s.capacity :: write out xs

instance [Codec κ] [Codec α] [Mem κ] [Mem α] : Codec (Dict κ α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    let entries : List (κ × α) ← Codec.read
    register i #[.entries (entries.map fun p => (Mem.enc p.1, Mem.enc p.2))]
    return ⟨i,nil⟩
  write out d :=
    let entries := d.entries out.final
    (if out.input.next ≤ d.id then 0 else d.id) :: d.nil.toNat :: entries.length ::
      ((entries.map (write out)).mergeSort (fun a b => decide (a ≤ b))).flatten

open Lean (ToJson toJson fromJson? Json)

structure Reply where
  kind : String
  output : List Nat := []
  issue : String := ""
  iteration : Nat := 0
  deriving ToJson

-- Exercise Go behavior with full shares. Proofs check fractional ownership.
def initial (input : Input) (choices : List (Nat × Nat × Nat)) : World where
  own l := if l.1 < input.next then 1 else 0
  heap l := ((input.objects.lookup l.1).getD #[])[l.2]?.getD .none
  next := input.next
  growth layout n := match choices.find? (fun p => p.1 == layout && p.2.1 == n) with
    | some p => p.2.2
    | none => 0

def observeCase [Codec A] [Codec B] (p : Program A B) (written : Output → A → List Nat)
    (words : List Nat) : Reply := Id.run do
  let some ((choices,a),input) := (Codec.read (α := List (Nat × Nat × Nat) × A)).run {words}
    | return {kind := "decode"}
  if !input.words.isEmpty then return {kind := "decode"}
  let w := initial input choices
  match compute (p.spec.pre w a) with
  | .error .unsupported => return {kind := "unsupported"}
  | .error _ => return {kind := "unsafe-pre"}
  | .ok b => if !b.val then return {kind := "discarded"}
  match run 4096 0 none w (p.vars a) (p.body w a) with
  | .error (.growth layout need) => return {kind := "growth", output := [layout, need]}
  | .error .guard => return {kind := "panic"}
  | .error .rejected => return {kind := "unreachable"}
  | .error (.assertion id) => return {kind := "assertion", output := [id]}
  | .error .fuel => return {kind := "fuel"}
  | .error .unsupported => return {kind := "unsupported"}
  | .ok r =>
    let .ret result := r.ending | return {kind := "unreachable"}
    let kind := match compute (p.spec.post w a result r.final) with
      | .error .unsupported => "partial"
      | .error _ => "unsafe-post"
      | .ok b => if b.val then "ok" else "failed"
    let issue := r.issue.getD ⟨"",0⟩
    let out := Output.mk input r.final
    return {kind, output := write out result ++ written out a, issue := issue.kind, iteration := issue.iteration}

-- Serve several programs from one process. A bare number selects the case
-- that answers the requests after it; a list of words is one request.
def serveCases (cases : Array (List Nat → Reply)) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut current := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let mut reply : Reply := {kind := "decode"}
    match Json.parse line with
    | .ok .null => reply := {kind := "ready"}
    | .ok json =>
      match fromJson? (α := Nat) json, fromJson? (α := List Nat) json with
      | .ok n, _ =>
        if n < cases.size then
          current := n
          reply := {kind := "ready"}
      | _, .ok words =>
        if let some observe := cases[current]? then reply := observe words
      | _, _ => pure ()
    | .error _ => pure ()
    stdout.putStrLn ("GV-REPLY " ++ (toJson reply).compress)
    stdout.flush

def serve [Codec A] [Codec B] (p : Program A B) (written : Output → A → List Nat) : IO Unit :=
  serveCases #[observeCase p written]

end GV.Concrete
