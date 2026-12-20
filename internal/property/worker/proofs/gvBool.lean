import Generated.internal.property.worker.gvBool
open GV
open GV.Mem

-- This worker helper uses the implicit safety and termination contract.
theorem verified : TotalCorrect program := by
  go_mem_quick program
