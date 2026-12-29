import Paper.Foundations.Safe.LowReduction
import Paper.Foundations.EffectiveCuts.CompleteLevels

/-! # What either conditional classification of the upper cut would imply -/

noncomputable section
namespace BoundaryDomains.Effective

/-- Both hardness transfers use the same input language, including negative thresholds. -/
theorem upper_cut_consequences (h : MNYCompression) (r : RealInput.Ordinary) :
    ((∀ p : ℕ → Prop, PiThree p → ManyOne p Low) →
      (PiThree Perfect ∧ ∀ p : ℕ → Prop, PiThree p → ManyOne p Perfect) ∧
      (PiThree Equality ∧ ∀ p : ℕ → Prop, PiThree p → ManyOne p Equality)) ∧
    (PiTwo Low → CompletePiTwo Perfect) := by
  have q := RealInput.finite_order r
  constructor
  · intro hlow
    exact ⟨⟨perfect_level q,fun p hp => (hlow p hp).trans low_perfect⟩,
      ⟨equality_level q,fun p hp => (hlow p hp).trans low_equality⟩⟩
  · intro hlow
    exact ⟨(hlow.and (high_level q)).ext (fun _ => le_antisymm_iff.symm),
      perfect_hardness h⟩

end BoundaryDomains.Effective
