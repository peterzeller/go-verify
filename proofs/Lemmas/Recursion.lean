import Generated.examples.recursion.Definitions_recursion

/-! Lemmas about the definitions in examples/recursion/recursion.goverify. -/

open GV
open Generated.examples.recursion.Definitions_recursion

namespace Lemmas

@[go_mem_lemmas]
theorem sum_append (a b : List Word) :
    eval («def.sum» (a ++ b)) = eval («def.sum» a) + eval («def.sum» b) := by
  induction a with
  | nil => simp [«def.sum».nil]
  | cons x xs ih => simp [«def.sum».cons, ih, BitVec.add_assoc]

@[go_mem_lemmas]
theorem count_append (a b : List Word) (p : Word → Expr Bool) :
    eval («def.count» (a ++ b) p) = eval («def.count» a p) + eval («def.count» b p) := by
  induction a with
  | nil => simp [«def.count».nil]
  | cons x xs ih =>
    simp only [List.cons_append, «def.count».cons, ih]
    split <;> omega

end Lemmas
