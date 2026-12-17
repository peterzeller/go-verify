import Lean
import Generated
import Proof

-- Check the proof against the expected declaration independently of notation
-- and open namespaces in the user's module. Audit everything used at this type.
theorem checkedClaim : GV.TotalCorrect program := verified

open Lean in
run_cmd do
  let axioms ← collectAxioms ``checkedClaim
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "disallowed proof dependency {ax}"
  IO.println "GO_VERIFY_AUDIT_OK"
