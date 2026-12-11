import Theoretical.Tiling.TilingMachineTableauModel

namespace NPOracle.GridTiling.TapeMachine

variable {Q S : Type} {n time padded : Nat}

/-- An accepting state with a self-loop can consume another step without
changing the tape or the head. -/
theorem stay_step (allowed : Transition Q S) (c : Config Q S n)
    (legal : allowed c.control (c.tape c.head) ⟨c.tape c.head, c.control, .stay⟩) :
    step allowed c c := by
  refine ⟨⟨c.tape c.head, c.control, .stay⟩, legal, rfl, ?_⟩
  cases c
  unfold Config.advance
  congr 1
  funext i
  split
  · next eq => rw [eq]
  · rfl

/-- Extend a bounded run to any larger exact clock when its last
configuration can stutter. Both endpoints are preserved. -/
theorem pad_run (allowed : Transition Q S) (configs : Fin (time + 1) → Config Q S n)
    (run : Run allowed configs) (extra : time ≤ padded)
    (stutter : step allowed (configs (Fin.last time)) (configs (Fin.last time))) :
    ∃ paddedRun : Fin (padded + 1) → Config Q S n,
      Run allowed paddedRun ∧ paddedRun 0 = configs 0 ∧
      paddedRun (Fin.last padded) = configs (Fin.last time) := by
  let clip (i : Fin (padded + 1)) : Fin (time + 1) :=
    ⟨min i.val time, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have last (i : Fin (padded + 1)) (large : time ≤ i.val) : clip i = Fin.last time :=
    Fin.ext (Nat.min_eq_right large)
  refine ⟨configs ∘ clip, ?_, congrArg configs (Fin.ext (Nat.zero_min _)), congrArg configs (last _ extra)⟩
  intro t u next
  by_cases before : u.val ≤ time
  · have ht : t.val ≤ time := by omega
    apply run (clip t) (clip u)
    simpa only [clip, Nat.min_eq_left ht, Nat.min_eq_left before] using next
  · have ht : time ≤ t.val := by omega
    have hu : time ≤ u.val := by omega
    change step allowed (configs (clip t)) (configs (clip u))
    rw [last t ht, last u hu]
    exact stutter

end NPOracle.GridTiling.TapeMachine
