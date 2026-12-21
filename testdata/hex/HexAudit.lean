import Proof.HexEncode
import Proof.HexDecode
import Proof.HexRoundTrip
import Lean

open HexProof

theorem checkedEncode : GV.Mem.TotalCorrect encode := encode_correct
theorem checkedDecode : GV.Mem.TotalCorrect decode := decode_correct

open Lean in
run_cmd do
  for name in [``checkedEncode, ``checkedDecode, ``roundTrip, ``inPlace] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "disallowed dependency {ax} in {name}"
