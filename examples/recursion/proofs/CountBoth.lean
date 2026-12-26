import Generated.examples.recursion.CountBoth
import Lemmas.Recursion
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_auto program
  -- For open goals, state the key facts with have, then run go-verify check.
