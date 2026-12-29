import Theoretical.Inverse.MixedMoments.MixedWriter
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # Cyclicity of the normalized trace and the two unitary terms -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Tracial Forms Finset

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d N : ℕ} {t ε : ℚ}

theorem orbit_mean (hN : 0 < N) (H : Square d) (W : Frame d) :
    mean (orbit N H W.val) = mean H := by
  have hc (j : ℕ) : (W.val^j * H * (star W.val)^j).trace = H.trace := by
    have hW : (star W.val)^j * W.val^j = 1 := by
      rw [← star_pow]
      exact (W^j).property.1
    rw [trace_mul_cycle,hW,one_mul]
  have hp : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mean,mean,orbit,trace_smul,trace_sum]
  simp only [hc,sum_const,card_range,nsmul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hp]

theorem mean_scalar [NeZero d] (t : ℚ) :
    mean ((t:ℂ) • (1:Square d)) = t := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos d).ne'
  rw [mean,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,mul_div_cancel_right₀ _ hd]

theorem term_norm [NeZero d] (hε : 0 < ε) (V : Frame d) :
    ‖((ε:ℂ)/2) • (V.val+star V.val)‖ ≤ (ε:ℝ) := by
  rw [norm_smul,norm_div,pos_norm hε,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_star,CStarRing.norm_coe_unitary]
  linarith

theorem residual_norm [NeZero d] (hN : 0 < N) (hε : 0 < ε) (H : Square d) (W V : Frame d) :
    ‖residual N t ε H W.val V.val‖ ≤ ‖H‖ + ‖(t:ℂ)‖ + (ε:ℝ) := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (orbit_norm H W hN) ?_)) (term_norm hε V))
  rw [norm_smul,norm_one,mul_one]

end BoundaryDomains.Moment
