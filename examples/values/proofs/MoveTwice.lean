import Generated
open GV
set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w a o valid access deps
  simp only [deps, true_and]
  simp [helper0, safe, eval, both, deref, Ref.writable, Ref.sameView, World.full]
  intro live
  refine ⟨access, live, ?_⟩
  intro p liveP _ _ read _ x y loc nil
  refine ⟨by rwa [loc, nil], liveP, ?_⟩
  intro q liveQ readQ _ _ _ x' y' loc' nil'
  have ok := And.intro (And.intro liveQ readQ) (And.intro live read)
  exact ⟨⟨ok, fun _ => ok⟩, ⟨by rw [x',x], y'.trans y⟩, loc'.trans loc, nil'.trans nil⟩
