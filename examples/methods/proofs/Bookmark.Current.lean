import Generated.examples.methods.Bookmark_2eCurrent
open GV hiding Ref Slice Dict World Contract Calls Meets Program Cmd LoopResult Stack Finishes TotalCorrect vc sound Inv rangeLoop resume read lookup subslice checkRegion elements indices size_signed capacity_signed
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_quick program
  -- For open goals, state the key facts with have, then run go-verify check.
