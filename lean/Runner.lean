import Execute

namespace GV.Concrete

-- The stream is typed by the actual Lean program signature. Values are
-- unsigned bit patterns. A struct is a product ending in Unit.
abbrev Reader := StateT (List Nat) Option

def nextWord : Reader Nat
  | [] => none
  | n :: ns => some (n,ns)

class Codec (α : Type) where
  read : Reader α
  write : α → List Nat

open Codec

instance : Codec Nat := ⟨nextWord, fun n => [n]⟩
instance : Codec Unit := ⟨pure (), fun _ => []⟩
instance : Codec Bool := ⟨do return (← nextWord) != 0, fun b => [b.toNat]⟩
instance : Codec (BitVec n) := ⟨do return BitVec.ofNat n (← nextWord), fun b => [b.toNat]⟩
instance : Codec Float := ⟨do return Float.ofBits (UInt64.ofNat (← nextWord)), fun b => [b.toBits.toNat]⟩
instance : Codec Float32 := ⟨do return Float32.ofBits (UInt32.ofNat (← nextWord)), fun b => [b.toBits.toNat]⟩

instance [Codec α] [Codec β] : Codec (α × β) where
  read := do return (← Codec.read, ← Codec.read)
  write p := write p.1 ++ write p.2

instance [Codec α] : Codec (List α) where
  read := do (List.range (← nextWord)).mapM fun _ => Codec.read
  write xs := xs.length :: xs.flatMap write

instance [Codec α] [Inhabited α] : Codec (GV.Ref α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    let v ← if nil then pure default else Codec.read
    return ⟨i,nil,v⟩
  write p := p.id :: p.nil.toNat :: (if p.nil then [] else write p.contents)

instance [Codec α] : Codec (Slice α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    let off ← nextWord
    let len ← nextWord
    let cap ← nextWord
    let xs : List α ← Codec.read
    if h : len ≤ cap ∧ off + cap ≤ xs.length ∧ cap < wordLimit ∧ (nil = true → cap = 0)
    then return ⟨xs,i,off,len,cap,nil,false,h⟩
    else failure
  write s := (if s.fresh then 0 else s.id) :: s.nil.toNat :: s.offset :: s.size :: s.capacity :: write s.backing

instance [Codec κ] [Codec α] : Codec (Dict κ α) where
  read := do
    let i ← nextWord
    let nil : Bool ← Codec.read
    let entries : List (κ × α) ← Codec.read
    if h : nil = true then
      if entries.isEmpty then return ⟨[],i,nil,by simp⟩ else failure
    else return ⟨entries,i,nil,by simp [h]⟩
  write d := d.id :: d.nil.toNat :: d.entries.length ::
    ((d.entries.map write).mergeSort (fun a b => decide (a ≤ b))).flatten

open Lean (ToJson toJson fromJson? Json)

structure Reply where
  kind : String
  output : List Nat := []
  issue : String := ""
  iteration : Nat := 0
  deriving ToJson

-- Exercise ordinary Go behavior with all concrete locations accessible.
-- Fractional ownership and its preservation are checked by the proof.
def withGrowth (choices : List (Nat × Nat × Nat)) : World :=
  ⟨⟨fun _ => 1, fun _ => Nat.zero_lt_succ 0, fun _ => 0⟩, fun _ => 1, fun layout n =>
    match choices.find? (fun p => p.1 == layout && p.2.1 == n) with
    | some p => p.2.2
    | none => 0⟩

def observeCase [Codec A] [Codec B] (p : Program A B) (words : List Nat) : Reply := Id.run do
  let some (choices,words) := (Codec.read (α := List (Nat × Nat × Nat))).run words
    | return {kind := "decode"}
  let world := withGrowth choices
  let some (a,[]) := (Codec.read (α := A)).run words | return {kind := "decode"}
  match compute (p.spec.pre world a) with
  | .error .unsupported => return {kind := "unsupported"}
  | .error _ => return {kind := "unsafe-pre"}
  | .ok b => if !b.val then return {kind := "discarded"}
  match run 4096 none (p.body world a) with
  | .error (.growth layout need) => return {kind := "growth", output := [layout, need]}
  | .error .guard => return {kind := "panic"}
  | .error .rejected => return {kind := "unreachable"}
  | .error .fuel => return {kind := "fuel"}
  | .error .unsupported => return {kind := "unsupported"}
  | .ok r =>
    let kind := match compute (p.spec.post world a r.result) with
      | .error .unsupported => "partial"
      | .error _ => "unsafe-post"
      | .ok b => if b.val then "ok" else "failed"
    let issue := r.issue.getD ⟨"",0⟩
    return {kind, output := write r.result, issue := issue.kind, iteration := issue.iteration}

def serve [Codec A] [Codec B] (p : Program A B) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let reply := if line.trim == "null" then {kind := "ready"} else
      match Json.parse line >>= fromJson? (α := List Nat) with
      | .ok words => observeCase p words
      | .error _ => {kind := "decode"}
    stdout.putStrLn ("GV-REPLY " ++ (toJson reply).compress)
    stdout.flush

end GV.Concrete
