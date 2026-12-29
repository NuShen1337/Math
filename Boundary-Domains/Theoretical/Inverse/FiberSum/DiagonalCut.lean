import Statement.Inverse.GraphMinimum.FiberRelation
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # A bounded multiplier for rounding the spectrum at one half -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem round_multiplier (s : ℝ) :
    ∃ a : ℝ, |a| ≤ 2 ∧ s - (if s < 1/2 then 0 else 1) = (s*s-s)*a := by
  split
  · rename_i hs
    refine ⟨(s-1)⁻¹,?_,?_⟩
    · rw [abs_inv,inv_le_comm₀ (abs_pos.mpr (by linarith)) (by norm_num),
        abs_of_neg (by linarith : s-1 < 0)]
      linarith
    · rw [sub_zero,← mul_sub_one,mul_assoc,mul_inv_cancel₀ (by linarith),mul_one]
  · rename_i hs
    refine ⟨s⁻¹,?_,?_⟩
    · rw [abs_inv,abs_of_pos (by linarith : 0 < s)]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    · rw [← sub_one_mul,mul_assoc,mul_inv_cancel₀ (by linarith),mul_one]

end BoundaryDomains.Minimum
