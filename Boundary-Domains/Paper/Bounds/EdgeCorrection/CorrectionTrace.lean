import Paper.Bounds.EdgeCorrection.CorrectionSum

/-! # Trace accounting with one block in each orientation -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary Reduction Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem mask_trace_zero (e : (Σ v, Fin (r v)) ≃ Fin n) (hL : ∀ u, ¬ E u u) (H : Square n) :
    (masked E e H).trace = 0 := by
  simp only [masked,trace_sum]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  split
  · next he => exact directed_zero e H (fun h => hL u (h.symm ▸ he))
  · exact trace_zero _ _

theorem roots_trace (e : (Σ v, Fin (r v)) ≃ Fin n)
    (h : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) :
    (rootSum E e H).trace.re ≤ 2*(H.rank:ℝ)*edgeNumber E*w := by
  simp only [rootSum,trace_sum,Complex.re_sum]
  apply le_trans (b:=∑ u, (degree E u:ℝ) * ((H.rank:ℝ)*w))
  · refine sum_le_sum fun u _ => ?_
    have he : (degree E u:ℝ) * ((H.rank:ℝ)*w) =
        ∑ v, if E u v then (H.rank:ℝ)*w else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    rw [he]
    refine sum_le_sum fun v _ => ?_
    split
    · next hv =>
      exact (root_trace _).trans (mul_le_mul
        (Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
        ((edge_norm e u v H).trans (h u v hv)) (norm_nonneg _) (by positivity))
    · simp
  rw [← sum_mul,edgeNumber]
  exact le_of_eq (by ring)

theorem addition_trace_bound (e : (Σ v, Fin (r v)) ≃ Fin n) (hL : ∀ u, ¬ E u u)
    (hw : 0 ≤ w) (h : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) (hr : H.rank ≤ d) :
    (blockAddition E e H).trace.re ≤ 2*(d:ℝ)*edgeNumber E*w := by
  rw [blockAddition,trace_sub,mask_trace_zero e hL,sub_zero]
  apply (roots_trace e h).trans
  have ho : 0 ≤ edgeNumber E := by unfold edgeNumber; positivity
  gcongr

end BoundaryDomains.Bounds.Spectral
