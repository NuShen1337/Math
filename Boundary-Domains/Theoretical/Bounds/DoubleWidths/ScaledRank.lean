import Theoretical.Bounds.DoubleWidths.PositiveRounding
import Theoretical.Foundations.Tables.Edge

/-! # Bound the high spectrum by a scaled approximation of unchanged rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem scaled_rank (a : ℝ) (B : Square n) : (a • B).rank ≤ B.rank := by
  have h := rank_mul_le_right (a • (1:Square n)) B
  rwa [Matrix.smul_mul,Matrix.one_mul] at h

theorem regular_norm (ha : 0 < a) (ht : a < t/4) (he : ‖H-L‖ < a/2)
    (hb : ‖H-B‖ ≤ t/2) :
    ‖regular a L - (1+a)⁻¹ • B‖ ≤ t := by
  rw [regular,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h : L + a • (1:Square n) - B = ((H-B) + (L-H)) + a • (1:Square n) := by
    abel
  rw [h]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by linarith : 1 ≤ 1+a))).trans ?_
  have hu : ‖a • (1:Square n)‖ ≤ a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (projection_one n).norm_le_one
  rw [norm_sub_rev] at he
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le (H-B) (L-H)]

theorem regular_shift (hc : (regular a L).PosSemidef) (h : H.PosSemidef)
    (ha : 0 < a) (ht : a < t/4) (he : ‖H-L‖ < a/2) :
    above hc t ≤ above h (t/2) := by
  obtain ⟨B,_,hb,hr⟩ := truncate h (show 0 ≤ t/2 by linarith)
  exact (high_rank hc (regular_norm ha ht he hb)).trans ((scaled_rank _ B).trans_eq hr)

end BoundaryDomains.Bounds.Spectral
