open Lean in
run_cmd do
  for name in [``checkedCodec, ``roundTrip, ``inPlace] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "disallowed dependency {ax} in {name}"
