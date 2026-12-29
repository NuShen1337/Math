import Theoretical.Foundations.Costs.CountRules
import Theoretical.Foundations.Corners.CornerRead

/-! # Threshold calculus with nonunitary factors -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {d m : ℕ} {A B : Square d} {r s t : ℝ}

theorem badCount_left (h : ‖A‖ ≤ r) (B : Square d) (ht : 0 ≤ t) :
    badCount (A*B) (r*t) ≤ badCount B t := by
  obtain ⟨C,hc,hcr⟩ := spectral_cut B ht
  refine (badCount_le_rank (B := A*C) ?_).trans ((rank_mul_le_right _ _).trans hcr)
  rw [← Matrix.mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul h hc (norm_nonneg _) ((norm_nonneg _).trans h))

theorem badCount_right (A : Square d) (h : ‖B‖ ≤ r) (ht : 0 ≤ t) :
    badCount (A*B) (t*r) ≤ badCount A t := by
  obtain ⟨C,hc,hcr⟩ := spectral_cut A ht
  refine (badCount_le_rank (B := C*B) ?_).trans ((rank_mul_le_left _ _).trans hcr)
  rw [← Matrix.sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul hc h (norm_nonneg _) ht)

theorem badCount_sum {ι : Type*} (S : Finset ι) (A : ι → Square d)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    badCount (∑ i ∈ S, A i) (∑ i ∈ S, t i) ≤ ∑ i ∈ S, badCount (A i) (t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [badCount_at_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (badCount_add _ _ (ht i) (Finset.sum_nonneg fun j _ => ht j)).trans
      (Nat.add_le_add_left ih _)

theorem badCount_isometry {U : Block ℂ m d} (hu : Uᴴ*U = 1) (A : Square d) (ht : 0 ≤ t) :
    badCount (U*A*Uᴴ) t ≤ badCount A t := by
  obtain ⟨B,hb,hr⟩ := spectral_cut A ht
  refine (badCount_le_rank (B := U*B*Uᴴ) ?_).trans
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr))
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  have hn := frame_contraction hu
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (by rwa [l2_opNorm_conjTranspose])).trans ?_)
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hb)

end BoundaryDomains
