import Statement.Bounds.TwoIdeals.UniformRows
import Paper.Inverse.Limits.TraceNorm
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # The trace kernel is stable under multiplication by uniformly bounded rows -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem trace_zero (D : Tower) : TraceNull (0 : Family D) := by
  change Tendsto (fun i => hsSquare (0 : Square (D.ord i))) (D.ω : Filter D.index) (𝓝 0)
  simp [hsSquare]

theorem TraceNull.add (ha : TraceNull A) (hb : TraceNull B) : TraceNull (A+B) := by
  unfold TraceNull at *
  have ht := (ha.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hs_nonneg _) fun i => hs_sum_le (A.val i) (B.val i)

theorem TraceNull.adjoint (ha : TraceNull A) : TraceNull (star A) := by
  change Tendsto (fun i => hsSquare (A.val i)ᴴ) (D.ω : Filter D.index) (𝓝 0)
  simp_rw [hs_adj]
  exact ha

theorem TraceNull.left (ha : TraceNull A) (B : Family D) : TraceNull (B*A) := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i, ‖B.val i‖ ≤ c := B.property
  unfold TraceNull at *
  have ht := ha.const_mul (c^2)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hs_nonneg _) fun i => (hs_left (B.val i) (A.val i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (hs_nonneg _))

theorem TraceNull.right (ha : TraceNull A) (B : Family D) : TraceNull (A*B) := by
  simpa only [star_mul,star_star] using (ha.adjoint.left (star B)).adjoint

theorem TraceNull.means (ha : TraceNull A) :
    Tendsto (fun i => Tracial.mean (A.val i)) (D.ω : Filter D.index) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold TraceNull at ha
  have ht := ha.sqrt
  rw [Real.sqrt_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun _ => Real.le_sqrt_of_sq_le (Tracial.mean_bound _)

end BoundaryDomains.Bounds.TwoIdeals
