import Paper.Inverse.MixedMoments.MeanIdentities
import Paper.Inverse.MixedMoments.MatrixTraceCharge

/-! # The finite trace diagnostic without Hermiticity of the evaluated expression -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Tracial

open scoped Matrix Matrix.Norms.L2Operator

variable {d N : ℕ} {t ε : ℚ}

theorem trace_diagnostic [NeZero d] (hN : 0 < N) (hε : 0 < ε) (H : Square d)
    (W V : Frame d) :
    ‖mean H - (t:ℂ)‖ ≤ (ε:ℝ) + (‖H‖ + ‖(t:ℂ)‖ + (ε:ℝ)) *
      ((residual N t ε H W.val V.val).rank / (d:ℝ)) := by
  let R := residual N t ε H W.val V.val
  let S := ((ε:ℂ)/2) • (V.val+star V.val)
  have he : mean H - (t:ℂ) = mean S + mean R := by
    rw [show R = orbit N H W.val - (t:ℂ) • (1:Square d) - S from rfl,
      mean_sub,mean_sub,orbit_mean hN,mean_scalar]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((mean_norm S).trans (term_norm hε V)) ?_)
  exact (rank_mean R).trans (mul_le_mul_of_nonneg_right (residual_norm hN hε H W V)
    (by positivity))

end BoundaryDomains.Moment
