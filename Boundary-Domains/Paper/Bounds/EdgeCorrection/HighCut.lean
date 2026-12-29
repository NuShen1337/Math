import Paper.Bounds.EdgeCorrection.CorrectedGram
import Paper.Bounds.EdgeCorrection.CorrectionTrace

/-! # Degree control of the large spectrum after normalization -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem cut_contraction (h : 0 ≤ X) (Y : Square n) :
    ‖normalizer X * Y * normalizer X‖ ≤ ‖Y‖ := by
  have hn := normalize_contraction h
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)))

theorem high_degree (e : (Σ v, Fin (r v)) ≃ Fin n) (hs : ∀ u v, E u v → E v u)
    (hd : ∀ u, degree E u ≤ Δ) (hh : H.PosSemidef) (hw : 0 ≤ w)
    (he : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) (ht : 2*(Δ:ℝ)*w ≤ t) :
    above (corrected_positive e hs hh) t ≤ H.rank := by
  let L := normalizer (rootSum E e H)
  refine (high_rank _ (B:=L*H*L) ?_).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [edgeNormalized,L,Matrix.mul_add,Matrix.add_mul,add_sub_cancel_left]
  exact (cut_contraction (roots_positive E e H) _).trans
    ((block_norm_bound e hs hd hh.isHermitian hw he).trans ht)

theorem rank_sum_le (X Y : Square n) : (X+Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem trace_above (hp : X.PosSemidef) (t : ℝ) : (above hp t : ℝ)*t ≤ X.trace.re := by
  rw [above,← nsmul_eq_mul,← sum_const,sum_filter,hp.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next h => exact h.le
  · exact hp.eigenvalues_nonneg i

end BoundaryDomains.Bounds.Spectral
