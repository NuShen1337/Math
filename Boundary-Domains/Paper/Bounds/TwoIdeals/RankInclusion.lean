import Paper.Bounds.TwoIdeals.TraceClosure
import Theoretical.Inverse.RankIdeal.Pointwise
import Theoretical.Foundations.RankObstruction.Integral

/-! # Rank-null rows have vanishing normalized Hilbert–Schmidt norm -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem hs_rank {d : ℕ} (M : Square d) :
    hsSquare M ≤ ‖M‖^2 * ((M.rank:ℝ)/d) := by
  have he : ‖Mᴴ*M‖ ≤ ‖M‖^2 := by
    change ‖star M*M‖ ≤ _
    exact (norm_mul_le _ _).trans_eq (by rw [norm_star,sq])
  rw [hsSquare,← mul_div_assoc,mul_comm (‖M‖^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (psd_trace_le_rank_norm (posSemidef_conjTranspose_mul_self M)).trans
    (mul_le_mul (Nat.cast_le.mpr (rank_mul_le_right _ _)) he (norm_nonneg _) (by positivity))

theorem of_rank (ha : D.null A.val) : TraceNull A := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i, ‖A.val i‖ ≤ c := A.property
  unfold Tower.null at ha
  have ht := ha.const_mul (c^2)
  rw [mul_zero] at ht
  unfold TraceNull
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hs_nonneg _) (fun i => (hs_rank _).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (by positivity)

end BoundaryDomains.Bounds.TwoIdeals
