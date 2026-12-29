import Paper.Bounds.EdgeCorrection.BlockNormalize
import Paper.Bounds.EdgeCorrection.CorrectionSum

/-! # Positive Gram matrix with all diagonal and edge blocks prescribed -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem corrected_positive (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hh : H.PosSemidef) :
    (edgeNormalized E e H).PosSemidef := by
  have hp := (hh.add (block_positive e hs hh.isHermitian).posSemidef).conjTranspose_mul_mul_same
    (normalizer (rootSum E e H))
  rw [normalize_star] at hp
  exact hp

theorem corrected_diagonal (hL : ∀ v, ¬ E v v) (hi : ∀ v, block ℂ e v v H = 1)
    (v : V) : block ℂ e v v (edgeNormalized E e H) = 1 := by
  have h := roots_positive E e H
  have hv := roots_commute E e H v
  apply (block_normalize (Z:=1+rootSum E e H) h hv hv ?_).trans
  · rw [normalize_eq_one h,restrict_one]
  · rw [map_add,hi,blockAddition,map_sub,masked_at,ite_eq_right (hL v),sub_zero,
      map_add,restrict_one]

theorem corrected_edges (hL : ∀ v, ¬ E v v) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (H : Square n) {u v : V} (he : E u v) :
    block ℂ e u v (edgeNormalized E e H) = 0 := by
  have hu := roots_commute E e H u
  have hv := roots_commute E e H v
  have hne : u ≠ v := by rintro rfl; exact hL _ he
  apply (block_normalize (Z:=0) (roots_positive E e H) hu hv ?_).trans
  · rw [Matrix.mul_zero,Matrix.zero_mul,map_zero]
  · rw [map_add,blockAddition,map_sub,masked_at,ite_eq_left he,
      block_offdiag hne hu,zero_sub,add_neg_cancel,map_zero]

end BoundaryDomains.Bounds.Spectral
