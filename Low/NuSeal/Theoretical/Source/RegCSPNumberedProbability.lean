import Theoretical.Source.RegCSPNumberedAdapter
import Theoretical.Source.RegularConstraintValue

/-! Convert the actual upstream rational unsatisfiability value into the exact
probability of the repaired question experiment. Zero-order inputs are excluded
explicitly before defining the uniform edge experiment. -/
noncomputable section
namespace NuSeal.Exploration.RegCSPNumberedProbability
open RegularConstraintGame RegularEndpointGame RegCSPNumberedAdapter ProjectionGameProbability
variable {α : Type} [Fintype α] [Nonempty α] (R : Complexity.RegCSP α)
  [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D] [Complexity.NumEnc α]

omit [Fintype α] [Nonempty α] [Complexity.NumEnc R.graph.V]
  [Complexity.NumEnc R.graph.D] [Complexity.NumEnc α] in
theorem edgeCount_pos (hV : 0 < R.graph.order) :
    0 < edgeCount R.graph.order R.graph.deg :=
  Nat.mul_pos (Nat.mul_pos hV R.graph.deg_pos) (Nat.mul_pos (by decide) R.graph.deg_pos)

/-- The upstream minimum is used through its proved bound on every assignment. -/
theorem constraint_fraction_bound (hV : 0 < R.graph.order)
    (gap : ℚ) (hgap : gap ≤ R.unsatVal)
    (a : Fin R.graph.order → Fin (Fintype.card α)) :
    ((constraintSatisfied (data R) a).card : ℝ) ≤
      (1 - (gap : ℝ)) * (R.graph.order * R.graph.deg : ℕ) := by
  obtain ⟨b, rfl⟩ := (assignmentEquiv R).surjective a
  have hd : (0 : ℝ) < (R.graph.order * R.graph.deg : ℕ) := by
    exact_mod_cast Nat.mul_pos hV R.graph.deg_pos
  have hg := hgap.trans (R.unsatVal_le b)
  rw [Complexity.RegCSP.unsatFrac] at hg
  have hgr : (gap : ℝ) ≤ ((R.unsatDarts b).card : ℝ) /
      (R.graph.order * R.graph.deg : ℕ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hg
  have hmul := (le_div_iff₀ hd).mp hgr
  have htotal := satisfied_add_unsatisfied R (assignmentEquiv R b)
  rw [unsatisfied_card] at htotal
  have htotalR : ((constraintSatisfied (data R) (assignmentEquiv R b)).card : ℝ) +
      ((R.unsatDarts b).card : ℝ) = (R.graph.order * R.graph.deg : ℕ) := by
    exact_mod_cast htotal
  nlinarith

/-- This is the exact source-to-question-game probability bound, including
self-loop normalization and multiplicity-weighted sampling. -/
theorem question_probability_le_of_unsatVal (hV : 0 < R.graph.order)
    (hloc : LocallySatisfiable (diagonalized (data R)))
    (gap : ℚ) (hgap : gap ≤ R.unsatVal)
    (left : Fin (R.graph.order * R.graph.deg) → Fin (Fintype.card α))
    (right : Fin (R.graph.order * R.graph.deg) →
      Fin (Fintype.card α * Fintype.card α)) :
    (questionLaw (game (diagonalized (data R)) Fintype.card_pos)
      (edgeCount_pos R hV)).prob
      (fun z => questionProject (data R) Fintype.card_pos z.1 z.2 (right z.2) = left z.1)
      ≤ 1 - (gap : ℝ) / 2 :=
  RegularConstraintValue.question_probability_le (data R) Fintype.card_pos
    (edgeCount_pos R hV) hloc (gap : ℝ)
    (constraint_fraction_bound R hV gap hgap) left right

end NuSeal.Exploration.RegCSPNumberedProbability
#print axioms NuSeal.Exploration.RegCSPNumberedProbability.constraint_fraction_bound
#print axioms NuSeal.Exploration.RegCSPNumberedProbability.question_probability_le_of_unsatVal
