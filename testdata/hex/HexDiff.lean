import Proof.HexProgram
import Generated.Execute

namespace HexProof
open GV GV.Mem

-- Execute the same command trees as the proofs. Input occupies object 1.
-- The output is either a subslice of it or a separate buffer filled with 99.
private def buffer (id offset n : Nat) : Buffer :=
  if h : n < wordLimit then ⟨id, offset, n, n, false, Nat.le_refl n, h, by simp⟩ else default

private def world (src : Bytes) : World where
  ledger := ⟨fun _ => 1, fun _ => Nat.zero_lt_one, fun _ => 0⟩
  own l := if l.1 < 3 then 1 else 0
  next := 3
  growth _ n := n
  heap l := Mem.enc (if l.1 = 1 then src.getD l.2 0 else (99 : Byte))

def compareGo (encoding : Bool) (src : Bytes) (offset : Option Nat)
    (expected : Result) (dst : Bytes) : IO Unit := do
  let w := world src
  let target := match offset with
    | none => buffer 2 0 dst.length
    | some k => buffer 1 k dst.length
  let a : Args := ⟨target, buffer 1 0 src.length⟩
  let check (v : World) (r : Result) : IO Unit := do
    let out := (List.range target.size).map (get v target)
    unless r = expected ∧ out = dst do
      throw (IO.userError s!"Go and Lean disagree on {src}")
  -- Logical invariants use Expr.test. Concrete.run marks these unsupported
  -- for observation, but still evaluates the body, including every guard.
  if encoding then
    match Concrete.run 1000 none w (encode.body w a) with
    | .error e => throw (IO.userError s!"Encode: {repr e}")
    | .ok r => check r.final (r.result, none)
  else
    match Concrete.run 1000 none w (decode.body w a) with
    | .error e => throw (IO.userError s!"Decode: {repr e}")
    | .ok r => check r.final r.result

end HexProof
