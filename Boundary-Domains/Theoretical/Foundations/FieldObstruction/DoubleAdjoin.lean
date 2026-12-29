import Theoretical.Foundations.FieldObstruction.ImaginaryDegree

/-! # The two towers through the real root and the imaginary unit -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial IntermediateField
open scoped Classical ComplexConjugate IntermediateField

theorem real_simple_degree {r : ℝ} (hr : aeval (r:ℂ) testPolynomial = 0) :
    Module.finrank ℚ ℚ⟮(r:ℂ)⟯ = 4 := by
  have hi : IsIntegral ℚ (r:ℂ) := ⟨_,test_monic,hr⟩
  rw [IntermediateField.adjoin.finrank hi,
    ← minpoly.eq_of_irreducible_of_monic test_irreducible hr test_monic,test_degree]

theorem both_degrees {r : ℝ} (hr : aeval (r:ℂ) testPolynomial = 0) :
    Module.finrank ℚ ℚ⟮(r:ℂ),I⟯ = 8 ∧
    Module.finrank ℚ⟮I⟯ (ℚ⟮I⟯)⟮(r:ℂ)⟯ = 4 := by
  have h := Module.finrank_mul_finrank ℚ ℚ⟮(r:ℂ)⟯ (ℚ⟮(r:ℂ)⟯)⟮I⟯
  rw [real_simple_degree hr,imaginary_over_real_root] at h
  have he : Module.finrank ℚ (IntermediateField.restrictScalars ℚ
      ((ℚ⟮(r:ℂ)⟯)⟮I⟯)) = 8 := h.symm
  refine ⟨?_,?_⟩
  · rwa [adjoin_simple_adjoin_simple] at he
  rw [adjoin_simple_comm] at he
  have h' := Module.finrank_mul_finrank ℚ ℚ⟮I⟯ (ℚ⟮I⟯)⟮(r:ℂ)⟯
  rw [imaginary_over_rationals] at h'
  have h₂ : 2 * Module.finrank ℚ⟮I⟯ (ℚ⟮I⟯)⟮(r:ℂ)⟯ = 8 := h'.trans he
  omega

end BoundaryDomains.RankCost
