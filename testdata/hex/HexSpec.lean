import Generated.HexTables

namespace HexProof
open GV GV.Mem

abbrev Byte := BitVec 8
abbrev Buffer := Slice Byte

-- Specification in terms of ASCII codes and natural number arithmetic.
def lower (n : Nat) : Byte := BitVec.ofNat 8 (if n < 10 then 48+n else 87+n)

def digit (x : Byte) : Nat :=
  let n := x.toNat
  if 48 ≤ n ∧ n ≤ 57 then n-48
  else if 65 ≤ n ∧ n ≤ 70 then n-55
  else if 97 ≤ n ∧ n ≤ 102 then n-87
  else 255

def get (w : World) (s : Buffer) (i : Nat) : Byte := Mem.dec (w.heap (s.at i))

def ValidHex (w : World) (s : Buffer) : Prop :=
  s.size % 2 = 0 ∧ ∀ k, k < s.size → digit (get w s k) < 16

def Encodes (w : World) (s : Buffer) (k : Nat) (out : Byte) : Prop :=
  let x := (get w s (k / 2)).toNat
  out = lower (if k % 2 = 0 then x / 16 else x % 16)

def Decodes (w : World) (s : Buffer) (k : Nat) (out : Byte) : Prop :=
  let hi := digit (get w s (2*k))
  let lo := digit (get w s (2*k+1))
  hi < 16 ∧ lo < 16 ∧ out.toNat = 16 * hi + lo

inductive Error where
  | invalid (byte : Byte)
  | length
  deriving DecidableEq

abbrev Result := Nat × Option Error

-- Stop at the first malformed pair. An invalid final character takes
-- precedence over an odd length.
def Stop (w : World) (s : Buffer) (i : Nat) (err : Option Error) : Prop :=
  let p := get w s (2*i)
  let q := get w s (2*i+1)
  2*i ≤ s.size ∧
    (if 2*i = s.size then err = none
     else if digit p ≥ 16 then err = some (.invalid p)
     else if 2*i+1 = s.size then err = some .length
     else digit q ≥ 16 ∧ err = some (.invalid q))

theorem success {w : World} {s : Buffer} {i : Nat} {err : Option Error}
    (valid : ValidHex w s) (stop : Stop w s i err) : i = s.size / 2 ∧ err = none := by
  obtain ⟨even, digits⟩ := valid
  obtain ⟨bound, stop⟩ := stop
  split at stop
  · exact ⟨by omega, stop⟩
  · have hi := digits (2*i) (by omega)
    have lo := digits (2*i+1) (by omega)
    split at stop
    · omega
    split at stop
    · omega
    · omega

-- Check the actual string constants on their complete domains.
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem alphabet_ok : ∀ i : Fin 16, alphabet.getD i.val 0 = lower i.val := by
  decide +kernel

theorem reverse_ok : ∀ i : Fin 256,
    (reverseTable.getD i.val 0).toNat = digit (BitVec.ofNat 8 i.val) := by
  decide +kernel

theorem splitByte (x : Byte) :
    (x >>> 4).toNat = x.toNat / 16 ∧ (x &&& 15).toNat = x.toNat % 16 := by
  have h : ∀ i : Fin 256,
      ((BitVec.ofNat 8 i.val) >>> 4).toNat = i.val / 16 ∧
      ((BitVec.ofNat 8 i.val) &&& 15).toNat = i.val % 16 := by decide +kernel
  simpa using h x.toFin

theorem joinByte (a b : Byte) (ha : a.toNat < 16) (hb : b.toNat < 16) :
    ((a <<< 4) ||| b).toNat = 16*a.toNat + b.toNat := by
  have h : ∀ i j : Fin 16,
      ((BitVec.ofNat 8 i.val <<< 4) ||| BitVec.ofNat 8 j.val).toNat = 16*i.val + j.val := by
    decide +kernel
  simpa using h ⟨_, ha⟩ ⟨_, hb⟩

end HexProof
