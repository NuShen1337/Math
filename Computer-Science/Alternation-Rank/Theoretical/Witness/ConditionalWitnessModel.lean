import Theoretical.Witness.WitnessScheduleModel

open scoped BigOperators

namespace NPOracle

noncomputable def weightedEventMass {Ω : Type} [Fintype Ω]
    (prior : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ z, prior z * (if event z then 1 else 0)

/-- Each unseen address has conditional collision probability at most λ.
The inequality uses unnormalized fiber masses and includes fibers of probability zero. -/
def ObservationCollisionBound {labels marks : Nat} (prior : Witnesses labels marks → ℝ)
    (active : Fin labels → Prop) (collision : ℝ) : Prop :=
  ∀ (z₀ : Witnesses labels marks) (a : Address labels marks),
    weightedEventMass (fun z : ObservedWitnesses active z₀ => prior z.val)
      (fun z => NewlyMarked active z.val a) ≤
      collision * ∑ z : ObservedWitnesses active z₀, prior z.val

end NPOracle
