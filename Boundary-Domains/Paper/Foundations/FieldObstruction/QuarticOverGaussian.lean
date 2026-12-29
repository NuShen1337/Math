import Theoretical.Foundations.FieldObstruction.DoubleAdjoin
import Mathlib.Algebra.CharP.IntermediateField

/-! # The real expanding root retains its full degree over the Gaussian rationals -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial IntermediateField
open scoped Classical ComplexConjugate IntermediateField

theorem gaussian_minpoly {r : ℝ} (hr : aeval (r:ℂ) testPolynomial = 0) :
    testPolynomial.map (algebraMap ℚ ℚ⟮I⟯) = minpoly ℚ⟮I⟯ (r:ℂ) := by
  have hi : IsIntegral ℚ (r:ℂ) := ⟨_,test_monic,hr⟩
  have hj : IsIntegral ℚ⟮I⟯ (r:ℂ) := hi.tower_top
  have hz : aeval (r:ℂ) (testPolynomial.map (algebraMap ℚ ℚ⟮I⟯)) = 0 := by
    rw [aeval_map_algebraMap,hr]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hj) (test_monic.map _)
    (minpoly.dvd _ _ hz) ?_
  rw [natDegree_map,test_degree,← IntermediateField.adjoin.finrank hj,(both_degrees hr).2]

theorem gaussian_irreducible :
    Irreducible (testPolynomial.map (algebraMap ℚ ℚ⟮I⟯)) ∧
      ∃ r : ℝ, 3/2 < r ∧ aeval (r:ℂ) testPolynomial = 0 ∧
        Module.finrank ℚ ℚ⟮(r:ℂ)⟯ = 4 ∧ Module.finrank ℚ ℚ⟮(r:ℂ),I⟯ = 8 ∧
        Module.finrank ℚ⟮I⟯ (ℚ⟮I⟯)⟮(r:ℂ)⟯ = 4 := by
  obtain ⟨r,_,_,hr,ht,_⟩ := four_points
  have hn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hp := test_root hn ht
  refine ⟨?_,r,hr,hp,real_simple_degree hp,both_degrees hp⟩
  rw [gaussian_minpoly hp]
  exact minpoly.irreducible (IsIntegral.tower_top (R:=ℚ) ⟨_,test_monic,hp⟩)

end BoundaryDomains.RankCost
