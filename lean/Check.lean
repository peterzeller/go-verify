import Lean
open Lean Elab

/-!
Elaborate a proof file and audit its theorem in the same process.

The audit is built from constants, not from the proof's syntax, so notation,
macros and open namespaces in the proof cannot change what it checks. The
kernel checks that `verified` proves `GV.Mem.TotalCorrect program`, and the
proof may use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
This is the same audit as `Audit.lean`, without a second Lean process.
-/

def audit (env : Environment) : IO (Option String) := do
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let run : CoreM (Option String) := do
    let some verified := env.find? `verified | return some "missing theorem verified"
    let expected ← (Meta.mkAppM `GV.Mem.TotalCorrect #[mkConst `program]).run'
    addDecl <| .thmDecl {
      name := `checkedClaim, levelParams := [], type := expected,
      value := mkConst `verified (verified.levelParams.map fun _ => levelZero) }
    for ax in ← collectAxioms `checkedClaim do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        return some s!"disallowed proof dependency {ax}"
    return none
  match ← (run.run' ctx { env }).toBaseIO with
  | .ok r => return r
  | .error e => return some (← e.toMessageData.toString)

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | throw <| IO.userError "usage: check FILE"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let some env ← Lean.Elab.runFrontend input {} file `Proof (trustLevel := 1024) | return 1
  match ← audit env with
  | none => return 0
  | some msg => IO.eprintln s!"{file}: error: {msg}"; return 1
